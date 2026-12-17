import QLDPCEncoding.RoutedEncoder

namespace QLDPCEncoding.BitListing
variable {W : Type} {n : ℕ} (addr : W ≃ Fin n)

def writePlaced (x : Records W) (ls : List (List (Fin n × Fin n))) :=
  let a := wire addr
  concatWithWork (concatWithWork (layered a x.1.1) (layered a x.1.2))
    (concatWithWork (listWithWork a x.2.1) (layered writePair ls))

theorem remap {X Y : Type} (f : X → Y) (g : Y → Counted (List Bool)) (xs : List X) :
    listWithWork g (xs.map f) = listWithWork (fun x => g (f x)) xs := by
  unfold listWithWork
  simp only [List.foldl_map]
  rfl

theorem writePlaced_eq (x : Records W) :
    writePlaced addr x (x.2.2.map (List.map (SparseReadout.point addr))) = serialize addr x := by
  simp only [writePlaced,serialize,layered,remap]
  rfl

def pack (x : Records W) (z : Counted (List (List (Fin n × Fin n)))) :=
  let y := writePlaced addr x z.value
  (⟨y.value,z.work+y.work⟩ : Counted _)

theorem pack_spec (x : Records W) (f : List (List (CNOT W)) → Records W)
    (hf : ∀ l, f l = (x.1,x.2.1,l))
    (s : Option (List (List (CNOT W)))) (a : Option (Counted (List (List (Fin n × Fin n)))))
    (hs : ∀ l, s = some l → ∃ z, a = some z ∧ z.value = l.map (List.map (SparseReadout.point addr)))
    {y} (hy : s.map (fun l => serialize addr (f l)) = some y) :
    ∃ z out, a = some z ∧ a.map (pack addr x) = some out ∧
      out.value = y.value ∧ out.work = z.work + y.work := by
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨z,hz,hv⟩ := hs l hl
  refine ⟨z,pack addr x z,hz,by rw [hz];rfl,?_⟩
  have he : writePlaced addr x z.value = serialize addr (f l) := by
    rw [hv,hf]
    exact writePlaced_eq addr (x.1,x.2.1,l)
  simp only [pack,he,and_self]

end QLDPCEncoding.BitListing

namespace QLDPCEncoding.AddressLevel.Recipe
open BitListing AdditiveFFT
attribute [local instance] AddressLevel.eqX

variable {A : Type} [Fintype A] [DecidableEq A] {r b f : ℕ} [Nonempty (Fin r)]
    (R : Recipe A) (ok : R.Sound) (labels : Fin (Fintype.card A) ≃ A)
    {flip : A → A} {H J : Matrix (Fin r) A Bit}
    (D : PivotPattern flip H) (E : PivotPattern flip J)
    (p : D.Split) (q : E.Split)
    (m : LocalPlan D.localChange⁻¹) (k : LocalPlan E.localChange)
    (u : Fin b → Bits A) (v : Fin f → Bits A)

def routedOutput (w t : ℕ) : Option (Counted (List Bool)) :=
  if ht : 256 ≤ t then
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    (B.routedEncode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k w).map
      (pack (faceOrder labels B.level).symm (faceRecords B.level labels D E u v []))
  else none

set_option maxHeartbeats 300000 in
theorem routedOutput_spec (w t : ℕ) (ht : 256 ≤ t) (ha : 0 < Fintype.card A)
    {y} (he : R.output ok labels D E p q m k u v t = some y) :
    let B := R.assemble (Equiv.refl (Fin r)) t ht ok
    ∃ ls z, B.routedEncode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k w = some ls ∧
      R.routedOutput ok labels D E p q m k u v w t = some z ∧
      z.value = y.value ∧ z.work = ls.work+y.work := by
  intro B
  unfold output at he
  unfold routedOutput
  rw [dif_pos ht] at he ⊢
  refine pack_spec (faceOrder labels B.level).symm (faceRecords B.level labels D E u v [])
    (faceRecords B.level labels D E u v) (fun _ => rfl)
    (B.encode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k)
    (B.routedEncode (cardOrder (Equiv.refl (Fin r))) labels D E p q m k w) ?_ he
  intro l hl
  obtain ⟨_,_,ls,_,hz,hv,_⟩ := B.routedEncode_spec (cardOrder (Equiv.refl (Fin r)))
    labels D E p q m k w ha hl
  exact ⟨ls,hz,hv⟩

end QLDPCEncoding.AddressLevel.Recipe
