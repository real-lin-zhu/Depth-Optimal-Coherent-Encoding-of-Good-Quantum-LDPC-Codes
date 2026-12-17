import QLDPCEncoding.InverseInstructions

namespace QLDPCEncoding.AddressLevel.Recipe
open FastLine TailProjection ExpandingTowerLevel
attribute [local instance] AddressLevel.eqX

variable {I A : Type} [Fintype I] [DecidableEq I] {r : ℕ}

/-- The check listing and the inverse compiler share the very same
numbering. No choice of an abstract group equivalence occurs in the data. -/
structure Bundle (I : Type) [Fintype I] [DecidableEq I] (t : ℕ) (R : Recipe A) where
  level : AddressLevel A
  issued : Instructions I level t R.height
  numbered : R.run t = some level
  active : 0 < R.height → ∃ run, issued.call = .recurse run

private theorem seed_info {t : ℕ} {R : Recipe A}
    (h : ∃ B, R.run t = some B ∧ ∃ e : B.X ≃ FreeSeed.seed (t+2), B.ops.Models e) :
    (R.run t).isSome := by
  obtain ⟨B,hB,_⟩ := h
  simp [hB]

def assemble [Nonempty I] (rows : Fin r ≃ I) (t : ℕ) (ht : 256 ≤ t) {A : Type} :
    (R : Recipe A) → R.Sound → Bundle I t R
  | .base order g one, ok => by
    let R := Recipe.base order g one
    rw [Sound] at ok
    have hp := seed_info (ok t)
    let B := (R.run t).get hp
    have hb : R.run t = some B := (Option.some_get hp).symm
    have hs : ∃ e : B.X ≃ FreeSeed.seed (t+2), B.ops.Models e := by
      obtain ⟨Z,hZ,h⟩ := ok t
      have he : Z = B := Option.some.inj (hZ.symm.trans hb)
      exact he ▸ h
    exact ⟨B,Instructions.start I t ht B hs,hb,by simp [height]⟩
  | .next prior k j m u w P, ok => by
    rw [Sound] at ok
    let prev := assemble rows t ht prior ok.1
    let v := (prev.issued.pair k 95).extend u w P ok.2 rows
    refine ⟨_,v.pair j m,?_,fun _ => ⟨_,rfl⟩⟩
    have h := prev.numbered
    rw [run,build]
    rw [run] at h
    obtain ⟨z,hz,he⟩ := Option.map_eq_some_iff.mp h
    rw [hz]
    change some (((z.level.paired k 95).extend u w P).paired j m) = _
    rw [he]

def Bundle.layers {t : ℕ} {R : Recipe A} (B : Bundle I t R) : Generator I B.level.X :=
  match B.issued.call with
  | .recurse run => run
  | .seed _ => fun _ => none

theorem Bundle.correct {t : ℕ} {R : Recipe A} (B : Bundle I t R) (hh : 0 < R.height) :
    letI := B.issued.finite
    letI := B.level.ops.group B.issued.legal
    ∃ cost, Correct B.layers cost ∧
      (Fintype.card I ≤ t → ∀ d, LineEstimate d (R.height-1) cost) := by
  let _ := B.issued.finite
  let _ := B.level.ops.group B.issued.legal
  obtain ⟨cost,hc,hs⟩ := B.issued.certified
  obtain ⟨run,hr⟩ := B.active hh
  rw [hr] at hc
  refine ⟨cost,by rw [layers,hr]; exact hc,?_⟩
  intro ht d
  have hp := hs ht d
  rw [hr] at hp
  obtain ⟨i,hi,he⟩ := hp
  rw [show R.height-1 = i by omega]
  exact he

end QLDPCEncoding.AddressLevel.Recipe
