import QLDPCEncoding.AffineElimination

namespace QLDPCEncoding.BinaryKernelElimination

variable {n m : ℕ}

/-- Each right-hand side is either a unit vector at an active row or
zero. All columns use the same pivot scan and leading-bit selector. -/
def sectionColumns (M : Matrix (Fin m) (Fin n) Bit) (active : Fin m → Bool) :
    Counted (Columns n m) :=
  let cs := Vector.ofFn fun j : Fin m =>
    solve M (if active j then Pi.single j 1 else 0)
  ⟨cs.map Counted.value,(cs.toList.map Counted.work).sum⟩

theorem section_work (M : Matrix (Fin m) (Fin n) Bit) (active : Fin m → Bool) :
    (sectionColumns M active).work ≤ m * solveBudget m n := by
  let cs := Vector.ofFn fun j : Fin m =>
    solve M (if active j then Pi.single j 1 else 0)
  have h : ∀ z ∈ cs.toList, z.work ≤ solveBudget m n := by
    intro z hz
    simp only [cs,Vector.toList_ofFn,List.mem_ofFn] at hz
    obtain ⟨i,rfl⟩ := hz
    exact solve_work M _
  change (cs.toList.map Counted.work).sum ≤ _
  have bound (l : List (Counted (Word n))) (hl : ∀ z ∈ l, z.work ≤ solveBudget m n) :
      (l.map Counted.work).sum ≤ l.length * solveBudget m n := by
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))) (hl _ (by simp))
  simpa only [Vector.length_toList] using bound cs.toList h

def mask (active : Fin m → Bool) : Bits (Fin m) →ₗ[Bit] Bits (Fin m) :=
  LinearMap.pi fun i => if active i then LinearMap.proj i else 0

theorem mask_value (active : Fin m → Bool) (x : Bits (Fin m)) (i : Fin m) :
    mask active x i = if active i then x i else 0 := by
  simp [mask]; split <;> rfl

theorem section_value (M : Matrix (Fin m) (Fin n) Bit) (active : Fin m → Bool)
    (h : ∀ x, ∃ y, M.mulVec y = mask active x) (x : Bits (Fin m)) :
    M.mulVec (combine (sectionColumns M active).value x) = mask active x := by
  suffices he : (Matrix.toLin' M).comp (combine (sectionColumns M active).value) =
      mask active from DFunLike.congr_fun he x
  apply LinearMap.ext
  intro v
  have hu : v = ∑ j, v j • (Pi.single j 1 : Bits (Fin m)) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  rw [hu,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,LinearMap.comp_apply,combine_single]
  have hj : mask active (Pi.single j 1) =
      if active j then Pi.single j 1 else 0 := by
    funext i
    by_cases hi : i = j
    · subst i; simp [mask_value,ite_apply]
    · simp [mask_value,hi,ite_apply]
  have hc : (sectionColumns M active).value[j.val] =
      (solve M (mask active (Pi.single j 1))).value := by simp [sectionColumns,hj]
  rw [hc,Matrix.toLin'_apply,solve_value _ _ (h _)]

variable {R T : Type} (rows : Fin m ≃ R) (cols : Fin n ≃ T)
  (C : Bits T →ₗ[Bit] Bits R) (active : Fin m → Bool)

def restrictedMatrix : Matrix (Fin m) (Fin n) Bit :=
  LinearMap.toMatrix' ((mask active).comp ((LinearMap.funLeft Bit Bit rows).comp
    (C.comp (LinearMap.funLeft Bit Bit cols.symm))))

def orderedSection : Bits R →ₗ[Bit] Bits T :=
  (LinearMap.funLeft Bit Bit cols.symm).comp
    ((combine (sectionColumns (restrictedMatrix rows cols C active) active).value).comp
      (LinearMap.funLeft Bit Bit rows))

theorem orderedSection_value
    (h : ∀ x : Bits R, ∃ y, ∀ i, active (rows.symm i) → C y i = x i)
    (x : Bits R) (i : R) (hi : active (rows.symm i)) :
    C (orderedSection rows cols C active x) i = x i := by
  let M := restrictedMatrix rows cols C active
  have applyM (z : Bits (Fin n)) :
      M.mulVec z = mask active (fun j => C (fun t => z (cols.symm t)) (rows j)) := by
    unfold M restrictedMatrix
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
    rfl
  have hs (v : Bits (Fin m)) : ∃ y, M.mulVec y = mask active v := by
    obtain ⟨z,hz⟩ := h (fun i => v (rows.symm i))
    refine ⟨fun j => z (cols j),?_⟩
    rw [applyM]
    funext j
    simp only [Equiv.apply_symm_apply,mask_value]
    split
    · rename_i hj
      simpa using hz (rows j) (by simpa using hj)
    · rfl
  have he := congrFun (section_value M active hs (fun j => x (rows j))) (rows.symm i)
  rw [applyM,mask_value,mask_value,if_pos hi,if_pos hi,Equiv.apply_symm_apply] at he
  exact he

end QLDPCEncoding.BinaryKernelElimination
