import QLDPCEncoding.CornerProducts

namespace QLDPCEncoding.AddressLevel
open OrderedNativeChecks OrderedTranslationTerms BitListing

variable {A C D : Type} {a m n r b f : ℕ}

/-- Check numbers are implicit in the stream. Restoring them by position recovers
the original numbered rows, including rows of weight zero. -/
def writeRows (xs : Incidences m n) :=
  layered (wire (Equiv.refl (Fin n))) (xs.map Prod.snd)

def RowBudget (xs : Incidences m n) (degree multiplications : ℕ) : Prop :=
  (List.finRange m).zip (xs.map Prod.snd) = xs ∧
  multiplications = (xs.map Prod.snd).flatten.length ∧
  multiplications ≤ m*degree^2 ∧
  (writeRows xs).work ≤ 17*(1+2*m+m*degree^2*(1+Nat.clog 2 n))

theorem recoverRows {xs ys : Incidences m n} {d e i j : ℕ}
    (hx : RowBudget xs d i) (hy : RowBudget ys e j)
    (he : (writeRows xs).value = (writeRows ys).value) : xs = ys := by
  have h : xs.map Prod.snd = ys.map Prod.snd :=
    IsPrefixCode.injective (layered_code _ (wire_code (Equiv.refl (Fin n)))) he
  exact hx.1.symm.trans ((congrArg (List.zip (List.finRange m)) h).trans hy.1)

variable (B : AddressLevel A) (labels : Fin a ≃ A) (flip : A → A)

theorem numberedBudget (order : Fin m ≃ Bool × Face C D B.X)
    (u : C → Bits A) (v : D → Bits A) (corner : Bool → Bool × Bool)
    (hc : corner = (fun h => (h,h)) ∨ corner = (fun h => (!h,h))) :
    let rows := emitRows B.ops.mul B.label B.label flip flip labels labels order corner u v
    RowBudget (indices order (faceOrder labels B) rows) a (products corner rows) := by
  intro rows
  let xs := indices order (faceOrder labels B) rows
  have he : xs.map Prod.fst = List.finRange m := by
    have h := emitRows_indices B.ops.mul B.label B.label flip flip labels labels order corner u v
    have hh := congrArg (List.map order.symm) h
    simpa [xs,indices,rows,enumerate,Function.comp_def] using hh
  have hl : (xs.map Prod.snd).length = m := by
    simpa using congrArg List.length he
  have hw : (xs.map Prod.snd).flatten.length = (rows.map Prod.snd).flatten.length := by
    simp [xs,indices,List.length_flatten,Function.comp_def]
  obtain ⟨hp,hb⟩ := products_eq B.ops.mul B.label B.label flip flip labels labels order u v corner hc
  change products corner rows = _ at hp
  rw [← pow_two] at hb
  refine ⟨?_,hp.trans hw.symm,hb,?_⟩
  · change (List.finRange m).zip (xs.map Prod.snd) = xs
    rw [← he]
    generalize xs = zs
    induction zs with
    | nil => rfl
    | cons p ps ih => simp [ih]
  · unfold writeRows
    apply (layered_work _ _ 1 (wire_width (Equiv.refl _))
      (fun x => by rw [wire_width,one_mul]; exact Nat.le_succ _) (xs.map Prod.snd)).trans
    rw [hl,hw,← hp]
    gcongr

variable (H J : Matrix (Fin r) A Bit)

theorem xBudget (V : Fin f → Bits A) :
    RowBudget (xRecords B labels flip H V) a
      (products (fun h => (h,h)) (emitX B.ops.mul B.label B.label flip flip labels labels
        (Equiv.refl _) (Equiv.refl _) B.order H V)) :=
  numberedBudget B labels flip _ H V _ (Or.inl rfl)

theorem zBudget (U : Fin b → Bits A) :
    RowBudget (zRecords B labels flip J U) a
      (products (fun h => (!h,h)) (emitZ B.ops.mul B.label B.label flip flip labels labels
        (Equiv.refl _) (Equiv.refl _) B.order U J)) :=
  numberedBudget B labels flip _ U J _ (Or.inr rfl)

end QLDPCEncoding.AddressLevel
