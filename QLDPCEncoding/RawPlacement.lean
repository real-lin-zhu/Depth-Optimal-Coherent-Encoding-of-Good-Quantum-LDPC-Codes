import QLDPCEncoding.PlacementBudget

namespace QLDPCEncoding.PrefixAllocation
variable {K : Type}

/-- Root records carry an integer ID and the number of temporary wires.
The reserved boundary block uses key zero. -/
structure Job where
  roots : List (ℕ × ℕ)
  gates : List ((ℕ × ℕ) × (ℕ × ℕ))

def records (sizes : K → ℕ) (key : K ↪ ℕ) (ks : List K) :=
  ks.map fun i => (key i,sizes i)

def Job.run (w b : ℕ) (j : Job) : Counted (Option (List (ℕ × ℕ))) := do
  let table := (0,b)::(j.roots.map fun p => (p.1+1,p.2))
  let cs ← locate w Prod.snd Prod.fst table (j.gates.map Prod.fst)
  let ts ← locate w Prod.snd Prod.fst table (j.gates.map Prod.snd)
  (⟨Option.map₂ List.zip cs ts,(j.gates.length+j.roots.length)*(8*w+8)⟩ : Counted _)

theorem starts_map (sizes : K → ℕ) (key : K → ℕ) (ks : List K) (b : ℕ) :
    let z := starts Prod.snd b (ks.map fun i => (key i,sizes i))
    z.value.map (fun r => (r.2,r.1.1)) =
      (starts sizes b ks).value.map (fun r => (r.2,key r.1)) ∧
    z.work = (starts sizes b ks).work := by
  induction ks generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons i ks ih =>
    obtain ⟨a,c⟩ := ih (b+sizes i)
    simp only [List.map_cons,starts,a,c,and_self]

theorem locate_map (w : ℕ) (sizes : K → ℕ) (key : K → ℕ) (ks : List K)
    (xs : List (ℕ × ℕ)) :
    locate w Prod.snd Prod.fst (ks.map fun i => (key i,sizes i)) xs =
      locate w sizes key ks xs := by
  obtain ⟨a,c⟩ := starts_map sizes key ks 0
  unfold locate
  apply Counted.mk.injEq _ _ _ _ |>.mpr
  simp only [Counted.bind_value,Counted.bind_work,a,c,List.length_map,and_self]

theorem run_eq (w b : ℕ) (sizes : K → ℕ) (key : K ↪ ℕ) (ks : List K)
    (xs : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    Job.run w b ⟨records sizes key ks,xs⟩ = batchGates w sizes key ks b xs := by
  have h : (0,b)::((records sizes key ks).map fun p => (p.1+1,p.2)) =
      (none :: ks.map some).map (fun i => (withKeys key i,withBoundary sizes b i)) := by
    simp only [records,List.map_cons,List.map_map]
    rfl
  simp only [Job.run,h,locate_map,batchGates,show (records sizes key ks).length = ks.length
    by simp [records]]

def runJobs (w b : ℕ) : List Job → Counted (Option (List (ℕ × ℕ)))
  | [] => pure (some [])
  | j::js => do
    let x ← j.run w b
    let y ← runJobs w b js
    (⟨Option.map₂ (· ++ ·) x y,(j.gates.length+1)*(w+1)⟩ : Counted _)

end QLDPCEncoding.PrefixAllocation
