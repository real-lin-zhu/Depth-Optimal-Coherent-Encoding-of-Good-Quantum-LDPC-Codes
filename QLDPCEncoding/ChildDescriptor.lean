import QLDPCEncoding.ChildTasks

namespace QLDPCEncoding.AdditiveFFT

structure TaskCode where
  dim : ℕ
  cap : ℕ
  stop : Bool
  deriving DecidableEq, Repr

def extraRows (m u v r : ℕ) := if v < m^3 then 0 else sharedSize u v r

abbrev Lane (m u v r : ℕ) := Fin (extraRows m u v r) ⊕ Fin v

def laneCode {m u v r : ℕ} : Lane m u v r → TaskCode
  | .inl _ => ⟨u,r,false⟩
  | .inr _ => ⟨if v < m^3 then u else u-1,r,decide (v < m^3)⟩

noncomputable section
variable {U R : Type} [Fintype U] [Fintype R] [DecidableEq U] [DecidableEq R]
  {m r p u v : ℕ}

def taskCode (t : Task) (stop : Bool) : TaskCode := ⟨t.dim,t.cap,stop⟩

def Request.laneOrder (q : Request U R r p) (h : q.planned m)
    (hu : Fintype.card U = u) (hv : Fintype.card R = v) (rows : Fin v ≃ R) :
    Lane m u v r ≃ q.labels.carrier := by
  subst u v
  cases q with
  | leaf =>
    have hz : extraRows m (Fintype.card U) (Fintype.card R) r = 0 := if_pos h
    letI : IsEmpty (Fin (extraRows m (Fintype.card U) (Fintype.card R) r)) := by
      rw [hz]; infer_instance
    exact (Equiv.emptySum _ _).trans rows
  | more s =>
    have he : extraRows m (Fintype.card U) (Fintype.card R) r =
        Fintype.card s.shared.carrier := (if_neg (Nat.not_lt.mpr h.1)).trans h.2.symm
    exact ((finCongr he).trans s.source.data.cols).sumCongr s.source.ord.rows

theorem Request.lanes (q : Request U R r p) (h : q.planned m)
    (hu : Fintype.card U = u) (hv : Fintype.card R = v) (rows : Fin v ≃ R) (ord : RowOrders U R) :
    ∀ j, taskCode (q.task ord (q.laneOrder h hu hv rows j)) q.direct = laneCode j := by
  subst u v
  cases q with
  | leaf =>
    change Fintype.card R < m^3 at h
    have hz : extraRows m (Fintype.card U) (Fintype.card R) r = 0 := if_pos h
    rintro (j|j)
    · have := j.isLt
      omega
    · rw [laneCode,if_pos h,decide_eq_true h]
      rfl
  | more s =>
    have hn := Nat.not_lt.mpr h.1
    rintro (j|j)
    · rfl
    · rw [laneCode,if_neg hn,decide_eq_false hn]
      let i := s.source.ord.rows j
      have hd : Fintype.card (ExceptVar (s.assign i)) = Fintype.card U - 1 := by
        rw [Fintype.card_subtype_compl (fun k => k = s.assign i)]
        simp
      change TaskCode.mk (Fintype.card (ExceptVar (s.assign i))) r false = _
      rw [hd]

end
end QLDPCEncoding.AdditiveFFT
