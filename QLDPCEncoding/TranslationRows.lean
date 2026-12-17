import QLDPCEncoding.NumericReindex
import QLDPCEncoding.ColumnCalls

namespace QLDPCEncoding.FastLine.NumericRows
open AdditiveFFT InverseListing

variable {I G : Type} [Group G] {n : ℕ} (ar : Arithmetic G)
    (o : Fin n ≃ (I × G)) (go : VisitOrder G) (ts : List (TranslationTerm I I G))

def scanTranslations : Counted NumericRows := do
  let ls ← Counted.scan ts fun t => Counted.scan go.items fun g => do
    let h ← ar.mul t.shift g
    (⟨((o.symm (t.source,g)).val,n+(o.symm (t.destination,h)).val),4⟩ : Counted _)
  return ⟨0,ls,.raw 0 []⟩

theorem scanTranslations_spec :
    (scanTranslations ar o go ts).value = translations o go ts ∧
    (scanTranslations ar o go ts).work ≤ ts.length*(go.items.length*(ar.limit+4)) := by
  constructor
  · simp only [scanTranslations,Counted.bind_value,Counted.pure_value,Counted.scan_value,
      (ar.product _ _).1,translations]
  · simp only [scanTranslations,Counted.bind_work,Counted.pure_work,Nat.add_zero]
    apply Counted.scan_work_le
    intro t _
    apply Counted.scan_work_le
    intro g _
    exact Nat.add_le_add_right (ar.product _ _).2 _

end QLDPCEncoding.FastLine.NumericRows
