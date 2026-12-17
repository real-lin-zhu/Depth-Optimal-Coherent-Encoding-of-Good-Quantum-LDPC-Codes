import QLDPCEncoding.TerminalEmission
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Pairing

namespace QLDPCEncoding.AdditiveFFT

def localKey (x : LocalName) : ℕ := 2 * (∑ i ∈ x.2, 2^i) + x.1.toNat

theorem localKey_injective : Function.Injective localKey := by
  rintro ⟨b,s⟩ ⟨c,t⟩ h
  have hi := Finset.geomSum_injective (n := 2) (le_refl _)
  cases b <;> cases c <;> simp [localKey] at h ⊢ <;>
    first | exact hi (by omega) | omega

def terminalKey : NamedSite ↪ ℕ where
  toFun x := Nat.pair x.1 (localKey x.2)
  inj' := by
    intro x y h
    obtain ⟨e,f⟩ := Nat.pair_eq_pair.mp h
    exact Prod.ext e (localKey_injective f)

theorem terminalKey_lt {m : ℕ} (x : NamedSite) (hi : x.1 < 2^m)
    (hs : ∀ i ∈ x.2.2, i < m) :
    terminalKey x < 2^(2*(m+1)) := by
  have h : localKey x.2 < 2^(m+1) := by
    have he := Nat.geomSum_lt (m := 2) (by decide) hs
    rw [pow_succ]
    unfold localKey
    cases x.2.1 <;> simp [Bool.toNat] <;> omega
  rw [Nat.mul_comm 2,pow_mul]
  exact (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left
    (by rw [pow_succ] at h ⊢; omega) 2)

theorem maskName_lt {d : ℕ} (s : Finset (Fin d)) : ∀ i ∈ maskName s, i < d := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
  exact j.isLt

theorem leafKey_lt {m i d r : ℕ} (hi : i < 2^m) (hd : d ≤ m) (v : LeafWire d r) :
    terminalKey (i,leafName v) < 2^(2*(m+1)) := by
  apply terminalKey_lt _ hi
  cases v with
  | inl s => exact fun j hj => (maskName_lt s.val j hj).trans_le hd
  | inr s => exact fun j hj => (maskName_lt s j hj).trans_le hd

theorem emittedKeys_lt {m : ℕ} {xs : List TaskCode} (hx : xs.length ≤ 2^m)
    (hd : ∀ x ∈ xs, x.dim ≤ m) {p : NamedGate}
    (hp : p ∈ (emitTerminal m xs).value.flatten) :
    terminalKey p.1 < 2^(2*(m+1)) ∧ terminalKey p.2 < 2^(2*(m+1)) := by
  obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp hp
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨row,hrow,hgates⟩ := List.mem_flatMap.mp hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hrow
  obtain ⟨⟨x,i⟩,hidx,rfl⟩ := List.mem_map.mp ht
  obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hidx
  simp only [List.getElem_zipIdx,Nat.zero_add,Prod.mk.injEq] at e
  have hi : i < 2^m := by
    rw [List.length_zipIdx] at hj
    exact e.2 ▸ hj.trans_le hx
  have hdim := hd x (e.1 ▸ List.getElem_mem _)
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hgates
  change g ∈ stageAt (leafTrace x) n at hg
  have hm : g ∈ (leafTrace x).flatten := by
    unfold stageAt at hg
    split at hg
    · exact List.mem_flatten.mpr ⟨_,List.getElem_mem _,hg⟩
    · contradiction
  obtain ⟨gs,hgs,hmem⟩ := List.mem_flatten.mp hm
  obtain ⟨us,_,rfl⟩ := List.mem_map.mp hgs
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hmem
  exact ⟨leafKey_lt hi hdim a.control,leafKey_lt hi hdim a.target⟩

end QLDPCEncoding.AdditiveFFT
