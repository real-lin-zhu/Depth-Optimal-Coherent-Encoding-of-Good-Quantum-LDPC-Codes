import QLDPCEncoding.RankProduct
import QLDPCEncoding.MaskNumbers

namespace QLDPCEncoding.TailProjection
open AdditiveFFT
variable {X : Type} {n : ℕ}

/-- Each update uses two indexed reads, an XOR and one write. -/
def sweep (e : X ≃ Fin n) : List (CNOT X) → Vector Bit n → Vector Bit n
  | [], a => a
  | g::gs, a =>
    let i := e g.target
    sweep e gs (a.set i (a[i]+a[e g.control]))

theorem sweep_spec [DecidableEq X] (e : X ≃ Fin n) (gs : List (CNOT X)) (a : Vector Bit n) :
    (fun x => (sweep e gs a)[e x]) = CNOT.run gs (fun x => a[e x]) := by
  induction gs generalizing a with
  | nil => rfl
  | cons g gs ih =>
    rw [sweep,ih]
    change CNOT.run gs _ = CNOT.run gs (g.apply _)
    congr 1
    funext x
    by_cases h : g.target = x
    · subst x
      simp [CNOT.apply]
    · have hh : (e g.target).val ≠ (e x).val := fun he => h (e.injective (Fin.ext he))
      simp [CNOT.apply,h,hh]

variable {I : Type} [DecidableEq I] [Fintype I] (v : Fin (Fintype.card I) ≃ I)

def maskIndex : Finset I ≃ Fin (2^Fintype.card I) :=
  let e := (WireTag.masks v).encode
  let f := fun i => v.finsetCongr (RowMap.slot (Equiv.refl _) (le_refl _) i)
  have h (i) : e (f i) = i := Fin.ext (maskNumber_slot v i)
  ⟨e,f,fun _ => e.injective (h _),h⟩

def cacheTable (u : Bits (Finset I)) : Counted (Vector Bit (2^Fintype.card I)) :=
  let e := maskIndex v
  let gs := (prefixLayers v).flatten
  ⟨sweep e gs (Vector.ofFn fun i => u (e.symm i)ᶜ),2^Fintype.card I+4*gs.length⟩

theorem cacheTable_spec (u : Bits (Finset I)) :
    (∀ s, (cacheTable v u).value[maskIndex v sᶜ] = readTable v u s) ∧
    (cacheTable v u).work ≤ (1+4*Fintype.card I)*2^Fintype.card I := by
  constructor
  · intro s
    unfold cacheTable readTable
    dsimp only
    have h := congrFun (sweep_spec (maskIndex v) (prefixLayers v).flatten
      (Vector.ofFn fun i => u ((maskIndex v).symm i)ᶜ)) sᶜ
    simpa using h
  · simp only [cacheTable,prefixLayers,CNOT.embedLayers_gateCount]
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _
      (TailEvaluation.numberedTransform_spec _).2.2.1) _

variable {J : Type} {d : ℕ} (jo : Fin d ≃ J) (u : J → J → Bits (Finset I))

def tables :=
  Vector.ofFn fun i => Vector.ofFn fun j => cacheTable v (u (jo i) (jo j))

def tableLookup : J → J → Bits (Finset I) :=
  let a := tables v jo u
  fun i j s => a[(jo.symm i).val][(jo.symm j).val].value[maskIndex v sᶜ]

theorem tableLookup_eq : tableLookup v jo u = fun i j => readTable v (u i j) := by
  funext i j s
  simp only [tableLookup,tables,Vector.getElem_ofFn,Fin.eta,Equiv.apply_symm_apply]
  exact (cacheTable_spec v (u i j)).1 s

theorem tables_work :
    (∑ i : Fin d, ∑ j : Fin d, (tables v jo u)[i.val][j.val].work) ≤
      d*d*((1+4*Fintype.card I)*2^Fintype.card I) := by
  apply le_trans (b := ∑ _ : Fin d, ∑ _ : Fin d, (1+4*Fintype.card I)*2^Fintype.card I)
  · refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [tables,Vector.getElem_ofFn]
    exact (cacheTable_spec v (u (jo i) (jo j))).2
  · simp [mul_assoc]

end QLDPCEncoding.TailProjection
