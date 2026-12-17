import QLDPCEncoding.RecordOrder

namespace QLDPCEncoding.BitListing
variable {α β : Type}

/-- Resolve numbered wire requests in a single pass. Repeated requests
reuse the source record. A missing source is reported as failure. -/
def resolve (w : ℕ) : List (α × ℕ) → List (β × ℕ) → Counted (Option (List (α × β)))
  | [], _ => pure (some [])
  | _::_, [] => ⟨none,1⟩
  | x::xs, y::ys =>
    if y.2 < x.2 then
      let z := resolve w (x::xs) ys
      ⟨z.value,4*w+4+z.work⟩
    else if x.2 = y.2 then
      let z := resolve w xs (y::ys)
      ⟨z.value.map ((x.1,y.1) :: ·),4*w+4+z.work⟩
    else ⟨none,4*w+4⟩
termination_by xs ys => xs.length+ys.length

def ordered {γ : Type} (xs : List (γ × ℕ)) :=
  xs.Pairwise fun x y => x.2 ≤ y.2

/-- The mathematical lookup f is only used in the specification. -/
theorem resolve_spec (w : ℕ) (f : ℕ → β) (xs : List (α × ℕ)) (ys : List (β × ℕ))
    (hx : ordered xs) (hy : ordered ys)
    (hs : ∀ y ∈ ys, y.1 = f y.2)
    (hit : ∀ x ∈ xs, (f x.2,x.2) ∈ ys) :
    (resolve w xs ys).value = some (xs.map fun x => (x.1,f x.2)) ∧
    (resolve w xs ys).work ≤ (xs.length+ys.length)*(4*w+4) := by
  induction xs,ys using resolve.induct w with
  | case1 ys => simp [resolve]
  | case2 x xs => simpa using hit x List.mem_cons_self
  | case3 x xs y ys h ih =>
    obtain ⟨_,ht⟩ := List.pairwise_cons.mp hy
    have hk : ∀ t ∈ x::xs, (f t.2,t.2) ∈ ys := by
      intro t hv
      have he : x.2 ≤ t.2 := by
        rcases List.mem_cons.mp hv with rfl|hm
        · exact le_rfl
        · exact (List.pairwise_cons.mp hx).1 t hm
      rcases List.mem_cons.mp (hit t hv) with eq|hm
      · have := congrArg Prod.snd eq
        change t.2 = y.2 at this
        omega
      · exact hm
    obtain ⟨e,b⟩ := ih hx ht (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hk
    rw [resolve,if_pos h]
    refine ⟨e,(Nat.add_le_add_left b _).trans ?_⟩
    simp only [List.length_cons]
    exact le_of_eq (by ring)
  | case4 x xs y ys h eq ih =>
    obtain ⟨e,b⟩ := ih (List.pairwise_cons.mp hx).2 hy hs
      (fun t ht => hit t (List.mem_cons_of_mem _ ht))
    rw [resolve,if_neg h,if_pos eq]
    refine ⟨?_,(Nat.add_le_add_left b _).trans ?_⟩
    · simp only [e,Option.map_some,List.map_cons,hs y List.mem_cons_self,eq]
    · simp only [List.length_cons]
      exact le_of_eq (by ring)
  | case5 x xs y ys h ne =>
    have hv := hit x List.mem_cons_self
    rcases List.mem_cons.mp hv with e|hm
    · exact (ne (congrArg Prod.snd e)).elim
    · exact (ne (le_antisymm (Nat.le_of_not_gt h) ((List.pairwise_cons.mp hy).1 _ hm))).elim

def route (w : ℕ) (xs : List (α × ℕ)) (ys : List (β × ℕ)) := do
  let us ← sortRecords keyLE w xs
  let vs ← sortRecords keyLE w ys
  resolve w us vs

private theorem sortByKey (w : ℕ) (xs : List (α × ℕ)) :
    let z := sortRecords keyLE w xs
    z.value.Perm xs ∧ ordered z.value ∧
    z.work ≤ xs.length*((5*Nat.clog 2 xs.length+1)*(w+1)) := by
  have ht (x y z : α × ℕ) : keyLE x y → keyLE y z → keyLE x z := by
    simp only [keyLE,decide_eq_true_eq]
    exact le_trans
  have ha (x y : α × ℕ) : keyLE x y || keyLE y x := by simp [keyLE,le_total]
  simpa only [ordered,keyLE,decide_eq_true_eq] using sortRecords_spec keyLE w xs ht ha

theorem route_spec (w : ℕ) (f : ℕ → β) (xs : List (α × ℕ)) (ys : List (β × ℕ))
    (hs : ∀ y ∈ ys, y.1 = f y.2)
    (hit : ∀ x ∈ xs, (f x.2,x.2) ∈ ys) :
    let m := xs.length+ys.length
    (∃ out, (route w xs ys).value = some out ∧
      out.Perm (xs.map fun x => (x.1,f x.2))) ∧
      (route w xs ys).work ≤ m*((5*Nat.clog 2 m+5)*(w+1)) := by
  intro m
  obtain ⟨px,hx,bx⟩ := sortByKey w xs
  obtain ⟨py,hy,by'⟩ := sortByKey w ys
  obtain ⟨he,hb⟩ := resolve_spec w f _ _ hx hy
    (fun y h => hs y (py.mem_iff.mp h))
    (fun x h => py.mem_iff.mpr (hit x (px.mem_iff.mp h)))
  rw [px.length_eq,py.length_eq] at hb
  unfold route
  simp only [Counted.bind_work,Counted.bind_value]
  refine ⟨⟨_,he,px.map _⟩,(Nat.add_le_add bx (Nat.add_le_add by' hb)).trans ?_⟩
  have h (i : ℕ) (hi : i ≤ m) : Nat.clog 2 i ≤ Nat.clog 2 m :=
    Nat.clog_le_of_le_pow (hi.trans (Nat.le_pow_clog (by decide) m))
  calc
    _ ≤ xs.length*((5*Nat.clog 2 m+1)*(w+1)) +
        (ys.length*((5*Nat.clog 2 m+1)*(w+1)) + m*(4*w+4)) := by
      have h₁ := h xs.length (Nat.le_add_right _ _)
      have h₂ := h ys.length (Nat.le_add_left _ _)
      gcongr
    _ = _ := by unfold m; ring

end QLDPCEncoding.BitListing
