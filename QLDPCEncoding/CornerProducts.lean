import QLDPCEncoding.AddressChecks
import QLDPCEncoding.ScheduleListing

namespace QLDPCEncoding.OrderedNativeChecks
open OrderedTranslationTerms

variable {A B X C D : Type} {a b m : ℕ}
    (mul : X → X → X) (genL : A → X) (genR : B → X)
    (flipL : A → A) (flipR : B → B) (as : Fin a ≃ A) (bs : Fin b ≃ B)
    (order : Fin m ≃ Bool × Face C D X) (u : C → Bits A) (v : D → Bits B)

/-- Each active side in cornerAddress invokes one group multiplication per entry. -/
def products (corner : Bool → Bool × Bool)
    (rows : List ((Bool × Face C D X) × List (Face A B X))) : ℕ :=
  (rows.map fun p =>
    let sides := corner p.1.1
    (sides.1.toNat + sides.2.toNat) * p.2.length).sum

private theorem balanced (xs : List (Bool × Face C D X)) (w : Face C D X → ℕ)
    (h : (xs.map (fun i => (!i.1,i.2))).Perm xs) :
    (xs.map (fun i => (i.1.toNat + i.1.toNat) * w i.2)).sum =
      (xs.map (fun i => w i.2)).sum := by
  have hs := (h.map (fun i => (i.1.toNat + i.1.toNat) * w i.2)).sum_eq
  rw [List.map_map] at hs
  have aux (ys : List (Bool × Face C D X)) :
      (ys.map ((fun i => (i.1.toNat + i.1.toNat) * w i.2) ∘
        (fun i => (!i.1,i.2)))).sum +
      (ys.map (fun i => (i.1.toNat + i.1.toNat) * w i.2)).sum =
      2 * (ys.map (fun i => w i.2)).sum := by
    induction ys with
    | nil => simp
    | cons i ys ih =>
      simp only [List.map_cons,List.sum_cons,Function.comp_apply] at ih ⊢
      rcases i with ⟨b,j⟩
      cases b <;> simp only [Bool.not_false,Bool.not_true,Bool.toNat_false,Bool.toNat_true] <;> omega
  specialize aux xs
  omega

theorem products_eq (corner : Bool → Bool × Bool)
    (hc : corner = (fun h => (h,h)) ∨ corner = (fun h => (!h,h))) :
    let rows := emitRows mul genL genR flipL flipR as bs order corner u v
    products corner rows = (rows.map Prod.snd).flatten.length ∧
      products corner rows ≤ m*(a*b) := by
  intro rows
  suffices he : products corner rows = (rows.map Prod.snd).flatten.length from
    ⟨he,he.le.trans (incidenceCount mul genL genR flipL flipR as bs order corner u v).2⟩
  let w := fun j : Face C D X =>
    ((enumerate as).filter (fun i => decide (u j.1 i ≠ 0))).length *
    ((enumerate bs).filter (fun i => decide (v j.2.1 i ≠ 0))).length
  simp only [products,rows,emitRows,List.length_flatten,List.map_map,Function.comp_def,
    rowSupport,NativeCheckEmission.support,List.length_map,List.length_product]
  rcases hc with rfl | rfl
  · apply balanced (enumerate order) w
    let e : Equiv.Perm (Bool × Face C D X) := Equiv.prodCongr Equiv.boolNot (Equiv.refl _)
    change ((enumerate order).map e).Perm _
    apply List.perm_ext_iff_of_nodup ((enumerate_nodup order).map e.injective)
      (enumerate_nodup order) |>.mpr
    intro i
    exact iff_of_true (List.mem_map.mpr ⟨e.symm i,mem_enumerate _ _,e.apply_symm_apply i⟩)
      (mem_enumerate _ _)
  · have h (i : Bool) : (!i).toNat + i.toNat = 1 := by cases i <;> decide
    simp only [h,one_mul]

end QLDPCEncoding.OrderedNativeChecks
