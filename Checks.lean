import QLDPCEncoding
import Lean.Util.CollectAxioms

open QLDPCEncoding

section
open AdditiveFFT FastLine SparseReadout

#guard (KeyBlock.joinBits 3 (.raw 2 [1,0]) [.raw 2 [1],.raw 4 [0,3]]).value ==
  (TailEvaluation.digits 4 8,[5,0,3].map (TailEvaluation.digits 4))
#guard (KeyBlock.joinBits 0 (.raw 0 []) []).value == ([false],[])

private def testPlacement (n : ℕ) :=
  let o := Equiv.refl (Fin 1)
  let a := unitRows (WireOrder.numbered o).toVisitOrder
  let l := placeLines (cardOrder (Equiv.refl (Fin n))) (cardOrder o) (cardOrder o)
    (Equiv.refl _) [[(0,0)]] a
  l.map fun ls => (ls.flatten.length,ls.length)

#guard testPlacement 2 == some (16,16)
#guard testPlacement 1 == none

private def routedTest :=
  let o := Equiv.refl (Fin 1)
  let a := unitRows (WireOrder.numbered o).toVisitOrder
  let lines := cardOrder (Equiv.refl (Fin 2))
  let dst := ((Equiv.refl (Fin 2)).prodCongr finSumFinEquiv).trans finProdFinEquiv
  let l := placeLines lines (cardOrder o) (cardOrder o) (Equiv.refl _) [[(0,0)]] a
  let z := routePlaced lines (cardOrder o) (cardOrder o) (Equiv.refl _) dst 6 [[(0,0)]] a
  match l,z with
  | some ls,some out => out.value == ls.map (List.map (point dst)) && out.value.length == 16
  | _,_ => false

#guard routedTest

#guard (labelLookup 4 [6,1,4] [4,6,4,1]).value == some [2,0,2,1]
#guard (labelLookup 4 [] []).value == some []
#guard (labelLookup 4 [2,4] [1]).value == none
#guard (lowOrder 4 1).items.length == 5
#guard (FastLine.highOrder 4 1).items.length == 5
#guard (NumericRows.lift 2 2 (NumericRows.identity 2)).layers ==
  [[(0,4),(2,6),(1,5),(3,7)]]
#guard (NumericRows.compose 2 (NumericRows.identity 2) (NumericRows.identity 2)).layers ==
  [[(0,4),(1,5)],[(4,2),(5,3)],[(0,4),(1,5)]]

#guard (TailEvaluation.numericTransform 2).value == [[(0,2),(1,3)],[(0,1),(2,3)]]
#guard (TailEvaluation.numericPass 2 #v[1,1,1,1]).value == some #v[1,0,0,0]
#guard (TailEvaluation.executePairs [(0,2)] #v[1,0]).isNone
#guard ((TailEvaluation.indexedPass 2 #v[1,1,1,1]).value.map (fun t => t.vector 2)) ==
  some #v[1,0,0,0]
#guard (BinaryAddress.subtractBits (TailEvaluation.digits 4 7)
  (TailEvaluation.digits 4 8) false).value.1
#guard (BinaryAddress.subtractBits (TailEvaluation.digits 4 8)
  (TailEvaluation.digits 4 8) false).value == (false,TailEvaluation.digits 4 0)
#guard (NumericRows.liftBits 5 2 3 4 2 (TailEvaluation.digits 5 3)).value ==
  TailEvaluation.digits 5 11
#guard (NumericRows.liftBits 5 2 3 4 2 (TailEvaluation.digits 5 5)).value ==
  TailEvaluation.digits 5 21
#guard (NumericRows.liftWordLayer 5 2 3 4 []).work == 1
#guard (BinaryAddress.readPort (Equiv.refl (Fin 3)) 3 5
  (TailEvaluation.digits 5 21)).value.map (fun z => z.1.val) == some 2
#guard (LabelQuery.affine 5 3 7 4).value == TailEvaluation.digits 5 31
#guard (TailEvaluation.BitStore.run 1 [(0,2)] .zero).value.isNone
#guard (TailEvaluation.BitStore.run 1 [(2,0)] .zero).value.isNone
#guard ((TailEvaluation.BitStore.run 1 [(0,1),(0,1)]
  (TailEvaluation.BitStore.load 1 0 [1,0]).value).value.map (fun t => t.vector 1)) ==
  some #v[1,0]
#guard (NumericRows.liftLayer 3 32 8 []).isEmpty

#guard (InverseListing.gatherBits 4 (r := 2) (n := 2) (d := 4)
  #v[#v[0,1],#v[1,0]] (fun i => (#v[(1,0),(0,0),(1,0),(1,1)])[i])).value ==
    some #v[1,0,1,0]

#guard (TailProjection.cacheTable (cardOrder (Equiv.refl (Fin 2))) (fun _ => 1)).value.toList ==
  [1,0,0,0]
end

#guard (AdditiveFFT.leafLayers 3 1).length == 7
#guard (AdditiveFFT.leafCopy 3 1).length == 4

#guard (BinaryAddress.combine 5 (TailEvaluation.digits 5 6) (TailEvaluation.digits 5 3)
  (TailEvaluation.digits 5 4)).value == TailEvaluation.digits 5 22
#guard (AdditiveFFT.denseTerminal (n := 2) (by decide) 1 [⟨0,0,false⟩]).value ==
  some [true,true,false,true,false,true,false,true,false,false]
#guard (BitListing.numberKeys 5 [3,4,2,2,4,1,3]).value == [1,2,3,4]
#guard (AdditiveFFT.writeTerminal (n := 2) 1 [⟨0,0,false⟩]
  [(1,AdditiveFFT.terminalKey (0,true,∅)),(0,AdditiveFFT.terminalKey (0,false,∅))]).value ==
  some [true,true,false,true,false,true,false,true,false,false]
#guard (AdditiveFFT.writeTerminal (n := 2) 1 [⟨0,0,false⟩]
  [(0,AdditiveFFT.terminalKey (0,false,∅))]).value == none
#guard (AdditiveFFT.terminalSchedule 3 [(0,⟨2,1,false⟩),(1,⟨1,0,false⟩)]).map
  List.length == [3,3,4,2,2,0,0]
#guard ((AdditiveFFT.nodeLayers 3 0 3 2).map fun x =>
  (x.prepare.length,x.prepare.flatten.length,x.restore.length,x.restore.flatten.length)) ==
    some (24,7,5,8)

section
open AdditiveFFT
private def smallBanks (_ : Fin 2) : Bank :=
  ⟨⟨Fin 2⟩,WireOrder.numbered (Equiv.refl _)⟩
private def variedBanks (i : Fin 2) : Bank :=
  Bank.ofOrder (WireOrder.numbered (Equiv.refl (Fin (1+2*i.val))))
private def variedOrder := (WireOrder.numbered (Equiv.refl (Fin 2))).toVisitOrder
#guard (Bank.family variedOrder variedBanks).order.scan.keys == [0,3,4,5]
#guard ((Bank.family variedOrder variedBanks).order.directory.map
  (fun p => (p.1.val,p.2))) == [(0,0),(1,3),(2,4),(3,5)]
private def smallKeys : Fin 2 ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩
private def checkPorts : List (List (Port smallBanks × Port smallBanks)) :=
  [[(.inl 4,.inr ⟨0,(1 : Fin 2)⟩)],[],
    [(.inr ⟨1,(1 : Fin 2)⟩,.inl 4),(.inr ⟨0,(1 : Fin 2)⟩,.inl 2)]]
#guard (translatePorts smallBanks smallKeys 6 [1,0] checkPorts).value ==
  some [[((0,4),(1,1))],[],[((2,1),(0,4)),((1,1),(0,2))]]
#guard (translatePorts smallBanks smallKeys 6 [0] checkPorts).value == none
#guard ((buildTree 3 0 2 ⟨⟨Fin 3⟩,2,cardOrder (Equiv.refl _)⟩).map
    fun c => (c.preBank.order.items.length,c.postBank.order.items.length)) == some (7,8)
end

section
open AdditiveFFT
private def testTask : Task := ⟨⟨Fin 3⟩,2,cardOrder (Equiv.refl _)⟩
private def testOrder := (WireOrder.numbered (Equiv.refl (Fin 1))).toVisitOrder
private def passLengths :=
  (buildTree 3 0 2 testTask).map fun c =>
    let p := (c.preparePass 0 2).2
    let r := (c.returnPass 0 2).2
    let z := batchLayers (t := fun _ => testTask) testOrder (fun _ => c)
      (fun _ => 2) 0 10
    (p.layers.length,p.layers.flatten.length,r.layers.length,r.layers.flatten.length,
      z.2.length,z.2.flatten.length)
#guard passLengths == some (48,7,10,8,21,24)
private def intervalLengths (q : ℕ) (bs : List (List (Fin 2))) :=
  (compileInterval 3 0 (fun _ => testTask) (fun _ => 2) q 10 bs).map
    fun ls => (ls.2.length,ls.2.flatten.length)
#guard intervalLengths 3 [[1],[0]] == some (42,48)
#guard intervalLengths 3 [[1,0]] == none
#guard intervalLengths 6 [[1,0]] == some (21,48)
#guard intervalLengths 6 [[0,0]] == none
private def forestLengths (r : ℕ) :=
  (compileForest 8 0 2 2 512 r (fun _ => testTask) testOrder).map fun c =>
    (c.memory.order.items.length,c.layers.length,c.layers.flatten.length)
#guard forestLengths 0 == some (8,17,31)
#guard forestLengths 1 == some (23,86,62)
#guard forestLengths 2 == some (38,155,93)
end

open AdditiveFFT in
private def slicedLengths :=
  (EvalTree.slicedLayers (cardOrder (Equiv.refl (Fin 1))) (cardOrder (Equiv.refl (Fin 2)))
    3 0 1 1 8).map fun s => (s.1.order.items.length,s.2.length,s.2.flatten.length)
#guard slicedLengths == some (38,21,72)

section
open AdditiveFFT
private def support3 : Finset (Finset (Fin 3)) := {∅,{0},{2}}
private theorem cap3 : ∀ a ∈ support3, a.card ≤ 1 := by decide
private def evalSizes :=
  (evaluationLayers (Equiv.refl _) support3 cap3).map fun c =>
    (c.workspace.order.items.length,c.forward.length,c.forward.flatten.length,
      c.backward.length,c.backward.flatten.length)
private def fastSizes :=
  (fastLayers (Equiv.refl _) support3 cap3 0 1 8).map fun c =>
    (c.1.order.items.length,c.2.length,c.2.flatten.length)
private def evalBits :=
  (evaluationLayers (Equiv.refl _) support3 cap3).map fun c =>
    let z := c.exportBoth (Equiv.refl _) (evaluatorWidth 3)
    (z.1.value.map List.length,z.2.value.map List.length)
private def reversedSupport3 : VisitOrder support3 :=
  let o := supportOrder (Equiv.refl _) support3
  ⟨o.items.reverse,o.unique.reverse.imp (fun h => Ne.symm h),fun i => List.mem_reverse.mpr (o.all i)⟩
#guard (supportKeys (Equiv.refl _) reversedSupport3).value == [0,1,4]
#guard ((evaluationLayers (Equiv.refl _) support3 cap3).map fun c =>
    let z := exportSorted (Equiv.refl _) reversedSupport3 c
    let r := c.exportBoth (Equiv.refl _) (evaluatorWidth 3)
    z.value == (r.1.value,r.2.value)) == some true
#guard evalBits == some (some 258,some 1495)
#guard evalSizes == some (0,7,27,32,130)
#guard fastSizes == some (40,19,78)
end

section
open QLDPCEncoding QLDPCEncoding.TailProjection QLDPCEncoding.FastLine
private def tailSizes {E : Finset (Finset (Fin 2))} (plan : TailPlan E 0) :=
  (tailLayers E (Equiv.refl _) (Equiv.refl _) (AdditiveFFT.cardOrder (Equiv.refl (Fin 1)))
    (fun _ _ s => if s = ∅ then 1 else 0) (p := 2) (by decide) plan).map fun c =>
    (c.2.length,c.2.flatten.length)
private def lowSample := tailSizes (E := lowSet 2 1)
  (.low (tails 2 1 (by decide)).1.1 (tails 2 1 (by decide)).1.2)
private def highSample := tailSizes (E := highSet 2 1)
  (.high (tails 2 1 (by decide)).2.1 (tails 2 1 (by decide)).2.2)
#guard lowSample == some (262,922)
#guard highSample == some (973,3389)
private def kernelSample :=
  let jo := AdditiveFFT.cardOrder (Equiv.refl (Fin 1))
  let go : VisitOrder Unit := ⟨[()], by simp, by simp⟩
  (kernelLayers (m := 3) 0 (by decide) ((Equiv.prodComm (Fin 1) (Finset (Fin 3))).trans
    ((Equiv.refl _).prodCongr (Equiv.ofUnique _ Unit)))
    jo (Equiv.refl _) go [⟨∅,∅,1⟩] (fun _ _ s => if s = ∅ then 1 else 0)).map fun r =>
    ((r.1 0).2.length,(r.2 (unitRows (AdditiveFFT.WireOrder.numbered jo).toVisitOrder)).2.length)
#guard kernelSample == some (8739,8964)
end

private def treeCounts (L : ℕ) :=
  (AdditiveFFT.buildTree 3 L 2 ⟨⟨Fin 3⟩,2,AdditiveFFT.cardOrder (Equiv.refl _)⟩).map
    fun c => (c.gates false,c.gates true)
#guard treeCounts 0 == some (7,8)
#guard treeCounts 1 == none

private def classSize (u v m p r : ℕ) :=
  (AdditiveFFT.classLayers (U := Fin u) (R := Fin v)
    ⟨AdditiveFFT.cardOrder (Equiv.refl _),AdditiveFFT.cardOrder (Equiv.refl _)⟩ m p r).map fun x =>
    (x.prepare.length,x.prepare.flatten.length,x.restore.length,x.restore.flatten.length)

#guard classSize 2 7 2 5 1 == some (1,21,1,28)
#guard classSize 2 8 2 5 1 == some (72,12300,9,128)
#guard classSize 2 8 2 2 1 == none
#guard (AdditiveFFT.chooseEntry 10 4).value == 210
section
open AdditiveFFT.TaskTape
#guard (blocks [] (marks 5) (marks 5)).value == []
#guard (blocks (marks 3) (marks 7) (marks 7)).value.length == 2
#guard (grow (marks 5) (marks 5) [] [()]).value == (marks 3,marks 8)
#guard (lanes (marks 4) (marks 3) (marks 3) (marks 1) (marks 63)).value.map decode ==
  AdditiveFFT.degreeCodes 4 3 3 1 63
#guard (lanes (marks 4) (marks 3) (marks 3) (marks 1) (marks 64)).value.map decode ==
  AdditiveFFT.degreeCodes 4 3 3 1 64
#guard (AdditiveFFT.TaskTape.run (L := 1) (Equiv.refl (Fin 10)) 15 15 2).value.map decode ==
  AdditiveFFT.nodeSchedule 15 1 15 2
end

#guard (AdditiveFFT.countedDegree (Equiv.refl (Fin 3)) 4).value.2 == TailEvaluation.digits 4 0
#guard (AdditiveFFT.countedDegree (Equiv.refl (Fin 3)) 2).value.2 == TailEvaluation.digits 4 3
#guard AdditiveFFT.scheduleFromHeaders (Equiv.refl (Fin 10)) 15 15 2 ==
  AdditiveFFT.nodeSchedule 15 1 15 2
#guard (AdditiveFFT.nodeProgram 15 1 15 2).value == AdditiveFFT.nodeSchedule 15 1 15 2
#guard (AdditiveFFT.visitPlan 14 1 1 1 (List.replicate 8 ⟨11,1,false⟩)).value ==
  (AdditiveFFT.numericPlan 14 1 1 1).terminal
#guard (AdditiveFFT.nodeSchedule 15 1 15 2).length == 56
#guard (AdditiveFFT.numericPlan 14 1 1 1).terminal.length == 88
#guard AdditiveFFT.evaluationDepth 20 3 == 41
#guard (BinaryAddress.coefficientScan 3).value.length == 8
#guard AdditiveFFT.intervalRounds 101 25 == 64
#guard (TailEvaluation.scanPacks id 5 [3,2,1,2]).value.2 == [[3],[2,1,2]]
#guard (PrefixAllocation.runJobs 8 4
  [⟨[(3,3),(2,2)], [((0,1),(4,2)),((3,0),(4,2))]⟩,
   ⟨[(2,2)], [((3,0),(0,1))]⟩]).value == some [(1,6),(7,6),(4,1)]

#guard (PrefixAllocation.batchGates 8 id (Function.Embedding.refl ℕ) [3,2] 4
  [((0,1),(4,2)),((3,0),(4,2))]).value == some [(1,6),(7,6)]
#guard (PrefixAllocation.starts id 0 [3,2,1]).value == [(3,0),(2,3),(1,5)]

#guard (BitListing.fetch 8 [2,0,2,1] [(3,1),(8,2),(5,0)]).value == some [8,5,8,3]
#guard (BitListing.fetch 8 [3] [(3,1),(8,2),(5,0)]).value == none

#guard (BitListing.recoverLayers 3
  [(some 5,4),(none,0),(some 5,1),(none,3),(none,2)]).value == [[5],[],[5]]

#guard (AdditiveFFT.degreeRows (Equiv.refl (Fin 4)) 2).length == 6
#guard (AdditiveFFT.withoutIndex (Equiv.refl (Fin 4)) 1 1).val == 2

open AdditiveFFT.BinaryField in
#guard
  let l := standard 3
  let p := pathAt l 5
  pathIndex l p == 5 && ((slotOrder l 5 2).symm (slotOrder l 5 2 ⟨29,by simp [l,standard]⟩)).val == 29

#guard
  let g : CNOT (Fin 2) := ⟨0,1,by decide⟩
  let m := (CNOT.circuitColumns (Equiv.refl _) id id [g]).value
  m 0 0 == 1 && m 1 0 == 1 && m 0 1 == 0 && m 1 1 == 1

#guard (AdditiveFFT.BinaryField.fieldLayers 2 1).length == 6
#guard (AdditiveFFT.BinaryField.fieldLayers 1 1).map List.length == [0,1]
#guard (AdditiveFFT.BinaryField.fieldLayers 2 0).flatten.length == 0

/- In the selected quadratic field, α² = α+1 and 1/α = α+1. -/
open AdditiveFFT.BinaryField in
#guard
  let one : Bits (Fin 2) := Pi.single 0 1
  let x : Bits (Fin 2) := Pi.single 1 1
  let f := modulus 2
  let y := multiply f x x
  let z := evalFactor f (by decide) [] x one
  let t := evalFactor f (by decide) [one] x (one+x)
  y 0 == 1 && y 1 == 1 && z 0 == 1 && z 1 == 1 && t 0 == 1 && t 1 == 0

#guard (AdditiveFFT.BinaryField.runSearch 3).value == some {0,1}

/- Degree one accepts X itself. For degrees two and three the first
irreducible candidates are X² + X + 1 and X³ + X + 1. -/
#guard AdditiveFFT.BinaryField.search 1 == some ∅
#guard AdditiveFFT.BinaryField.search 2 == some {0,1}
#guard AdditiveFFT.BinaryField.search 3 == some {0,1}

/-- The extension over one vertex and one unconstrained edge has order two. -/
private def extensionTest : Bool :=
  let B : AddressLevel (Fin 1) := { X := Fin 1, eqX := inferInstance, n := 1, order := Equiv.refl _, ops := ⟨0,fun _ _ => 0,fun _ => 0⟩, label := fun _ => 0 }
  let C := B.extend (Equiv.refl _) (Equiv.refl (Fin 0)) (0 : Matrix (Fin 0) (Fin 1) Bit)
  let x := C.label (true,true,0)
  C.n == 2 && C.order.symm x != C.order.symm C.ops.unit &&
    C.order.symm (C.ops.mul x x) == C.order.symm C.ops.unit
#guard extensionTest

/-- The rank-selected convolution discards repeated variables. -/
example (v w : Bits (Finset (Fin 3))) :
    (∑ u ∈ (Finset.univ : Finset (Fin 3)).powerset,
      TailEvaluation.ranked v u * TailEvaluation.ranked w u).coeff 3 =
      ∑ a ∈ (Finset.univ : Finset (Fin 3)).powerset, v a * w (Finset.univ \ a) := by
  simpa using TailEvaluation.rankedProduct v w Finset.univ

example (v : Bits (Finset (Fin 3))) :
    CNOT.run (TailEvaluation.full (Fin 3)).flatten v ∅ = v ∅ := by
  simp [TailEvaluation.fullRun]

example (a b c : Bit) :
    let u := AdditiveFFT.butterfly c a b false
    let v := AdditiveFFT.butterfly c a b true
    (u + c * (v + u), v + u) = (a,b) := AdditiveFFT.undo c a b

open QLDPCEncoding.FreeSeed.Arithmetic in
/- At truncation two, the elementary transvection with coefficient x
generates a group of order two. The identity is the first record. -/
#guard
  let e : Fixed := fun i j => if i = j then [1] else []
  let g : Fixed := fun i j => if i = 0 ∧ j = 1 then [FreeMonoid.of false] else e i j
  ((fromLevel [g] e 0).map fun z => z.value.2) == some [[0,1],[1,0]]

open QLDPCEncoding.FreeSeed.Arithmetic in
/- Four check rows per sector on eight wires. Each X row writes one
three-bit address. The empty Z rows retain their delimiters. -/
#guard
  let e : Fixed := fun i j => if i = j then [1] else []
  let g : Fixed := fun i j => if i = 0 ∧ j = 1 then [FreeMonoid.of false] else e i j
  let R := AddressLevel.Recipe.base (Equiv.refl (Fin 1)) (fun _ => g) e
  let as := finProdFinEquiv.symm.trans (finTwoEquiv.prodCongr (Equiv.refl (Fin 1)))
  let H : Matrix (Fin 1) (Bool × Fin 1) Bit := fun _ p => if p.1 then 1 else 0
  ((R.streams as id H 0 H H 0).map fun z => (z.1.value.length,z.2.value.length)) ==
    some (25,9)

/- The empty mask keeps a residual wire. The singleton mask instead
solves the single shared unknown. Parallel placement pads both to depth 24. -/
#guard
  let e := Equiv.refl (Fin 1)
  let B := AdditiveFFT.Suffix.batch e 1 e e id (p := 1) (by decide)
    (fun _ _ => (1 : Bit))
  let L := AdditiveFFT.Suffix.scanBatch e 1 e e id (p := 1) (by decide)
    (fun _ _ => (1 : Bit))
  B.layers.length == 24 && B.layers.flatten.length == 25 &&
    B.layers.map List.length == L.value.map List.length

/- Two input and output wires, three nonzero entries. Each of the three
copy or parity passes uses six gates and each link pass uses three. -/
#guard
  let M : Matrix (Fin 2) (Fin 2) Bit := fun j i => if i ≤ j then 1 else 0
  let L := RowMap.mapLayers (Equiv.refl _) (Equiv.refl _) (p := 1) (q := 1)
    (by decide) (by decide) M
  L.length == 11 && L.flatten.length == 24

#guard (FreeSeed.Arithmetic.productRead [[0,1],[1,0]] (1 : Fin 2) 1).value == 0
#guard (FreeSeed.Arithmetic.inverseRead [[0,1],[1,0]] 0 (1 : Fin 2)).value == some 1
#guard (FreeSeed.Arithmetic.inverseRead [[0,0],[0,0]] 1 (1 : Fin 2)).value == none

#guard
  let r : BinaryKernelElimination.Word 3 := #v[1,0,1]
  let t := BinaryKernelElimination.scanKernel [r,r]
  t.value.size == 2 && t.value.free.toList.map Fin.val == [1,2]

#guard (BinaryAddress.readAt 0 [] [7]).value == some 7
#guard (BinaryAddress.readAt 3 [false,false,true] [1,2,3,4,5]).value == some 5
#guard (BinaryAddress.readAt 3 [true,true,true] [1,2,3,4,5]).value == none
#guard (FastLine.lowOrder 4 2).items.length == 1
#guard (FastLine.highOrder 4 2).items.length == 5

/- Empty layers must survive lifting and count towards the record volume. -/
#guard
  let x : FastLine.NumericRows := ⟨0,[[],[(0,1)]],.raw 0 []⟩
  let b := FastLine.NumericRows.lift 1 2 x
  b.layers == [[],[(0,2),(1,3)]] && b.volume == 5 &&
    (FastLine.NumericRows.dyadic 1 x 1).volume == 57 &&
    (FastLine.NumericRows.dyadic 1 x 1).directory.keys == [0,1]

#guard (TailEvaluation.bitMasks 0).value == [[]]
#guard (TailEvaluation.bitMasks 2).value ==
  [[false,false],[true,false],[false,true],[true,true]]
#guard (AdditiveFFT.Suffix.scanActive (Equiv.refl (Fin 3)) 1).value.length == 4

#guard (TailEvaluation.numberedTransform 3).map List.length == [4,4,4]
#guard (TailEvaluation.numberedTransform 0).length == 0

/- Both output rows read one shared bit. Activating just the first
row forces the second coefficient into the residual table. -/
#guard
  let M : Matrix (Fin 2) (Fin 1) Bit := fun _ _ => 1
  let data := AdditiveFFT.Suffix.tables M (fun i => decide (i = 0))
  data.value.1[0][0] == 1 && data.value.1[1][0] == 0 &&
    data.value.2[0][0] == 0 && data.value.2[0][1] == 1 &&
    data.value.2[1][0] == 0 && data.value.2[1][1] == 1

/- A suffix with no unknowns still has its residual columns. -/
#guard
  let M : Matrix (Fin 1) (Fin 0) Bit := fun _ _ => 0
  let data := AdditiveFFT.Suffix.tables M (fun _ => false)
  data.value.2[0][0] == 1

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let root : Name := `QLDPCEncoding
  let results : List Name := [
    `QLDPCEncoding.FreeSeed.Arithmetic.fromLevel_ops,
    `QLDPCEncoding.AddressOps.Edge.basis_spec,
    `QLDPCEncoding.AddressOps.Edge.lift_models,
    `QLDPCEncoding.AddressLevel.size,
    `QLDPCEncoding.AddressLevel.paired_spec,
    `QLDPCEncoding.AddressLevel.extend_spec,
    `QLDPCEncoding.AddressLevel.generated_seed,
    `QLDPCEncoding.AddressLevel.Generated.next,
    `QLDPCEncoding.AddressLevel.exact_indices,
    `QLDPCEncoding.AddressLevel.checks,
    `QLDPCEncoding.AddressLevel.Generated.listed,
    `QLDPCEncoding.BinaryKernelElimination.solve_value,
    `QLDPCEncoding.BinaryKernelElimination.solve_work,
    `QLDPCEncoding.BinaryKernelElimination.section_work,
    `QLDPCEncoding.BinaryKernelElimination.orderedSection_value,
    `QLDPCEncoding.AdditiveFFT.linearPreimage,
    `QLDPCEncoding.AdditiveFFT.rowSplit,
    `QLDPCEncoding.AdditiveFFT.GroupReturn.sections,
    `QLDPCEncoding.ButterflyCircuit.ordered_spec,
    `QLDPCEncoding.AdditiveFFT.BinaryField.fieldLayers_spec,
    `QLDPCEncoding.AddressLevel.Recipe.boundedPolynomial,
    `QLDPCEncoding.AddressLevel.Recipe.rowPolynomial,
    `QLDPCEncoding.AddressLevel.Recipe.scale_next,
    `QLDPCEncoding.AddressLevel.measuredStream_spec,
    `QLDPCEncoding.AddressLevel.Meter.prepare_spec,
    `QLDPCEncoding.BinaryAddress.same_spec,
    `QLDPCEncoding.BinaryAddress.seek_spec,
    `QLDPCEncoding.BinaryAddress.vectorRead_spec,
    `QLDPCEncoding.AddressLevel.GroupDigits.compareBits_spec,
    `QLDPCEncoding.AddressLevel.GroupEnumeration.edgeCatalog_spec,
    `QLDPCEncoding.AddressLevel.GroupEnumeration.edgeKey_spec,
    `QLDPCEncoding.AddressLevel.Meter.scannedCell_spec,
    `QLDPCEncoding.AddressLevel.Meter.scannedAction_spec,
    `QLDPCEncoding.AddressLevel.Meter.scannedLabel_spec,
    `QLDPCEncoding.AddressLevel.Meter.scannedExtension,
    `QLDPCEncoding.AddressLevel.Meter.usePrepared_bound,
    `QLDPCEncoding.FreeSeed.Arithmetic.productRead_spec,
    `QLDPCEncoding.FreeSeed.Arithmetic.inverseRead_spec,
    `QLDPCEncoding.FreeSeed.Arithmetic.fromLevel_fits,
    `QLDPCEncoding.BinaryKernelElimination.access_spec,
    `QLDPCEncoding.BinaryKernelElimination.pivotStep_eq,
    `QLDPCEncoding.BinaryKernelElimination.scanKernel_spec,
    `QLDPCEncoding.AddressLevel.Meter.rowAt_eq,
    `QLDPCEncoding.AddressLevel.Recipe.build_depth,
    `QLDPCEncoding.AddressLevel.Recipe.Bounded.next,
    `QLDPCEncoding.AdditiveFFT.directOn,
    `QLDPCEncoding.AdditiveFFT.leafRun,
    `QLDPCEncoding.PrefixAllocation.starts_spec,
    `QLDPCEncoding.AdditiveFFT.EvalTree.packTasks_eq,
    `QLDPCEncoding.AdditiveFFT.EvalTree.packingWork_le,
    `QLDPCEncoding.AdditiveFFT.EvalTree.assignBatches_work,
    `QLDPCEncoding.BitListing.route_spec,
    `QLDPCEncoding.BitListing.fetch_spec,
    `QLDPCEncoding.BitListing.addressGates_spec,
    `QLDPCEncoding.SparseReadout.translated,
    `QLDPCEncoding.BitListing.sortRecords_spec,
    `QLDPCEncoding.BitListing.recoverLayers_spec,
    `QLDPCEncoding.BitListing.sortedOutput_spec,
    `QLDPCEncoding.CNOT.circuitColumns_value,
    `QLDPCEncoding.AdditiveFFT.interpolationMatrix_eq,
    `QLDPCEncoding.AdditiveFFT.matrixSweep_le,
    `QLDPCEncoding.AdditiveFFT.residualOrder_spec,
    `QLDPCEncoding.AdditiveFFT.degreeRows_spec,
    `QLDPCEncoding.AdditiveFFT.localCopy_spec,
    `QLDPCEncoding.AdditiveFFT.BinaryField.pathAt_rank,
    `QLDPCEncoding.AdditiveFFT.BinaryField.generateField_eq,
    `QLDPCEncoding.AdditiveFFT.BinaryField.generateField_work,
    `QLDPCEncoding.AdditiveFFT.groupFieldCost_le,
    `QLDPCEncoding.AdditiveFFT.BinaryField.modulus_irreducible,
    `QLDPCEncoding.AdditiveFFT.BinaryField.runSearch_eq,
    `QLDPCEncoding.AdditiveFFT.BinaryField.search_polynomial,
    `QLDPCEncoding.AdditiveFFT.BinaryField.columns_value,
    `QLDPCEncoding.AdditiveFFT.BinaryField.columns_work,
    `QLDPCEncoding.AdditiveFFT.BinaryField.factor_matrix,
    `QLDPCEncoding.AdditiveFFT.BinaryField.constants_value,
    `QLDPCEncoding.AdditiveFFT.BinaryField.constants_work,
    `QLDPCEncoding.TailEvaluation.bitMasks_eq,
    `QLDPCEncoding.AdditiveFFT.Suffix.scanBatch_work,
    `QLDPCEncoding.AdditiveFFT.ClassEmission.direct_eq,
    `QLDPCEncoding.AdditiveFFT.ClassEmission.direct_work,
    `QLDPCEncoding.AdditiveFFT.ClassEmission.emit_eq,
    `QLDPCEncoding.AdditiveFFT.ClassEmission.emit_work,
    `QLDPCEncoding.AdditiveFFT.ClassPlan.localWork_le,
    `QLDPCEncoding.AdditiveFFT.ClassPlan.run,
    `QLDPCEncoding.AdditiveFFT.LayerStream.paidClasses_spec,
    `QLDPCEncoding.AdditiveFFT.Split.cached_layers,
    `QLDPCEncoding.AdditiveFFT.EvalTree.countPlan_le,
    `QLDPCEncoding.AdditiveFFT.EvalTree.packCodes_spec,
    `QLDPCEncoding.AdditiveFFT.EvalTree.frontierScan_spec,
    `QLDPCEncoding.AddressLevel.Streamed.digitStreams,
    `QLDPCEncoding.BinaryAddress.face_spec,
    `QLDPCEncoding.AddressLevel.extend_lower,
    `QLDPCEncoding.AddressLevel.Recipe.logarithmicRows,
    `QLDPCEncoding.AddressLevel.Streamed.joint,
    `QLDPCEncoding.AdditiveFFT.EvalTree.listPlacedInterval,
    `QLDPCEncoding.PrefixAllocation.batchGates_spec,
    `QLDPCEncoding.AdditiveFFT.integerParameters,
    `QLDPCEncoding.AdditiveFFT.EvalTree.localGeneration,
    `QLDPCEncoding.AdditiveFFT.EvalTree.forestBatchBound,
    `QLDPCEncoding.AdditiveFFT.Suffix.batchCost,
    `QLDPCEncoding.AdditiveFFT.Suffix.tableScan,
    `QLDPCEncoding.AdditiveFFT.EvalTree.intervalJobs_bound,
    `QLDPCEncoding.AdditiveFFT.EvalTree.sectionScan,
    `QLDPCEncoding.AdditiveFFT.Suffix.tables_correct,
    `QLDPCEncoding.AdditiveFFT.Suffix.emit_correct,
    `QLDPCEncoding.AdditiveFFT.Suffix.emit_polynomial,
    `QLDPCEncoding.RowMap.indexed_link_gates,
    `QLDPCEncoding.AdditiveFFT.EvalTree.batchStep,
    `QLDPCEncoding.AdditiveFFT.EvalTree.PlacedBatch.generated,
    `QLDPCEncoding.AdditiveFFT.listBankGates_spec,
    `QLDPCEncoding.AdditiveFFT.translatePorts_spec,
    `QLDPCEncoding.AdditiveFFT.WireOrder.length,
    `QLDPCEncoding.AdditiveFFT.EvalTree.boundaryWidth,
    `QLDPCEncoding.Forward.publishOrdered,
    `QLDPCEncoding.Forward.parallelImage,
    `QLDPCEncoding.AdditiveFFT.EvalTree.ascent,
    `QLDPCEncoding.AdditiveFFT.EvalTree.downCircuit,
    `QLDPCEncoding.AdditiveFFT.EvalTree.descent,
    `QLDPCEncoding.AdditiveFFT.EvalTree.internalVolume,
    `QLDPCEncoding.AdditiveFFT.EvalTree.leafSaving,
    `QLDPCEncoding.AdditiveFFT.EvalTree.leavesZero,
    `QLDPCEncoding.AdditiveFFT.EvalTree.listingBound,
    `QLDPCEncoding.AdditiveFFT.EvalTree.packed,
    `QLDPCEncoding.AdditiveFFT.EvalTree.preparationBound,
    `QLDPCEncoding.AdditiveFFT.compileForest_spec,
    `QLDPCEncoding.AdditiveFFT.compileLevel_spec,
    `QLDPCEncoding.AdditiveFFT.EvalTree.familyCircuit,
    `QLDPCEncoding.AdditiveFFT.EvalTree.IntervalPlacement.compiled,
    `QLDPCEncoding.AdditiveFFT.compileLevel_linked,
    `QLDPCEncoding.AdditiveFFT.EvalTree.shrink,
    `QLDPCEncoding.AdditiveFFT.EvalTree.slicedAdder,
    `QLDPCEncoding.AdditiveFFT.terminalName_injective,
    `QLDPCEncoding.AdditiveFFT.terminalParallel,
    `QLDPCEncoding.AdditiveFFT.writeTerminal_spec,
    `QLDPCEncoding.AdditiveFFT.evaluationTerminal_spec,
    `QLDPCEncoding.AdditiveFFT.programTerminal_spec,
    `QLDPCEncoding.AdditiveFFT.visitPlan_spec,
    `QLDPCEncoding.BitListing.densePlacement,
    `QLDPCEncoding.BitListing.outputBlock,
    `QLDPCEncoding.AdditiveFFT.numericTerminal,
    `QLDPCEncoding.AdditiveFFT.EvalTree.emitTerminal_work,
    `QLDPCEncoding.LayerBlock.length_le,
    `QLDPCEncoding.Shared.publish_blocks,
    `QLDPCEncoding.AdditiveFFT.EvalTree.last,
    `QLDPCEncoding.AdditiveFFT.childCircuit,
    `QLDPCEncoding.AdditiveFFT.childDimensions,
    `QLDPCEncoding.AdditiveFFT.childTotals,
    `QLDPCEncoding.AdditiveFFT.childWiring,
    `QLDPCEncoding.AdditiveFFT.classify,
    `QLDPCEncoding.AdditiveFFT.nodeReturn,
    `QLDPCEncoding.AdditiveFFT.evaluationBoth,
    `QLDPCEncoding.AdditiveFFT.smallLayers_spec,
    `QLDPCEncoding.BorrowedReadout.orderedTranspose,
    `QLDPCEncoding.AdditiveFFT.fastEvaluation,
    `QLDPCEncoding.AdditiveFFT.groupedSplit,
    `QLDPCEncoding.AdditiveFFT.growTree,
    `QLDPCEncoding.AdditiveFFT.joinSlices,
    `QLDPCEncoding.AdditiveFFT.Transition.classLayers_spec,
    `QLDPCEncoding.AdditiveFFT.Transition.nodeLayers_spec,
    `QLDPCEncoding.AdditiveFFT.Transition.buildNode_spec,
    `QLDPCEncoding.AdditiveFFT.EvalTree.buildTree_spec,
    `QLDPCEncoding.AdditiveFFT.EvalTree.generatedCounts,
    `QLDPCEncoding.AdditiveFFT.buildTree_bounds,
    `QLDPCEncoding.AdditiveFFT.makeTransition,
    `QLDPCEncoding.AdditiveFFT.parameters,
    `QLDPCEncoding.AdditiveFFT.prepCircuit,
    `QLDPCEncoding.AdditiveFFT.prepCorrect,
    `QLDPCEncoding.AdditiveFFT.prepStorage,
    `QLDPCEncoding.AdditiveFFT.sliceStorage,
    `QLDPCEncoding.AdditiveFFT.slicedTree,
    `QLDPCEncoding.AdditiveFFT.volumeResidual,
    `QLDPCEncoding.BinaryKernelElimination.RowReduction.size,
    `QLDPCEncoding.BinaryKernelElimination.State.size,
    `QLDPCEncoding.BinaryKernelElimination.combine_apply,
    `QLDPCEncoding.BitListing.faithful,
    `QLDPCEncoding.BitListing.gate_work,
    `QLDPCEncoding.BitListing.list_nil,
    `QLDPCEncoding.BitListing.outputWork,
    `QLDPCEncoding.BitListing.rows_work,
    `QLDPCEncoding.BooleanFormula.size,
    `QLDPCEncoding.BooleanLayer.size,
    `QLDPCEncoding.BorrowedReadout.fromClean,
    `QLDPCEncoding.CayleyEdgeCoordinates.dualCoordinates_evaluation,
    `QLDPCEncoding.CayleyEdgeCoordinates.inverseLookup,
    `QLDPCEncoding.CayleyEdgeCoordinates.productLookup,
    `QLDPCEncoding.BinaryKernelElimination.kernelScan_spec,
    `QLDPCEncoding.CayleyEdgeCoordinates.actionTable_value,
    `QLDPCEncoding.CayleyEdgeCoordinates.preparation_work,
    `QLDPCEncoding.CayleyEdgeCoordinates.rows_length,
    `QLDPCEncoding.CayleyEdgeCoordinates.table_size_le,
    `QLDPCEncoding.CleanAddition.applyComputedPauli_gateDepth,
    `QLDPCEncoding.Counted.map_value,
    `QLDPCEncoding.Counted.map_work,
    `QLDPCEncoding.Counted.pure_value,
    `QLDPCEncoding.Counted.pure_work,
    `QLDPCEncoding.DegreeCorrection.borrow,
    `QLDPCEncoding.DegreeCorrection.exactCorrection,
    `QLDPCEncoding.DegreeCorrection.lifted,
    `QLDPCEncoding.DegreeCorrection.reversibleInverse,
    `QLDPCEncoding.EndpointSeparation.endpointSeparation,
    `QLDPCEncoding.ExpandingTowerLevel.fixedHeight,
    `QLDPCEncoding.ExpandingTowerLevel.freeFamily,
    `QLDPCEncoding.FastLine.WorkTrace.fits,
    `QLDPCEncoding.FastLine.baseCircuit,
    `QLDPCEncoding.FastLine.bothSmall,
    `QLDPCEncoding.FastLine.dyadicGap,
    `QLDPCEncoding.FastLine.gateScale,
    `QLDPCEncoding.AddressBlocks.quotientInverse,
    `QLDPCEncoding.AddressBlocks.quotientPower,
    `QLDPCEncoding.AddressBlocks.down_perm,
    `QLDPCEncoding.FastLine.gapIndex_spec,
    `QLDPCEncoding.FastLine.Call.issue,
    `QLDPCEncoding.AddressOps.Edge.compile_correct,
    `QLDPCEncoding.AddressLevel.Recipe.assemble,
    `QLDPCEncoding.AddressLevel.Recipe.Bundle.correct,
    `QLDPCEncoding.AddressLevel.Generated.indexed,
    `QLDPCEncoding.AddressLevel.Recipe.Bundle.both_spec,
    `QLDPCEncoding.AddressLevel.Recipe.Bundle.Scheduled.bounds,
    `QLDPCEncoding.InverseListing.gatherBits_spec,
    `QLDPCEncoding.InverseListing.prepare_spec,
    `QLDPCEncoding.InverseListing.constants_spec,
    `QLDPCEncoding.AddressOps.Edge.program_constants,
    `QLDPCEncoding.AddressLevel.Recipe.kernelConstantBound,
    `QLDPCEncoding.TailEvaluation.numericTransform_eq,
    `QLDPCEncoding.TailEvaluation.numericPass_reversed,
    `QLDPCEncoding.AdditiveFFT.VisitIndex.cache_eq,
    `QLDPCEncoding.AdditiveFFT.cachedTree_eq,
    `QLDPCEncoding.AdditiveFFT.cacheRows_bound,
    `QLDPCEncoding.AdditiveFFT.stagePrefixVisits_bound,
    `QLDPCEncoding.AdditiveFFT.VisitIndex.offsets_spec,
    `QLDPCEncoding.AdditiveFFT.verifiedOffsets,
    `QLDPCEncoding.AdditiveFFT.indexedGeneration,
    `QLDPCEncoding.AdditiveFFT.sliceCharge_covers,
    `QLDPCEncoding.TailProjection.TailPlan.twoCalls,
    `QLDPCEncoding.TailEvaluation.scanZeta_eq,
    `QLDPCEncoding.TailEvaluation.scanParallel_eq,
    `QLDPCEncoding.TailProjection.scanUpper_eq,
    `QLDPCEncoding.AdditiveFFT.scanSmall_eq,
    `QLDPCEncoding.TailProjection.twoTransformCalls,
    `QLDPCEncoding.AdditiveFFT.LabelQuery.binaryFinish_spec,
    `QLDPCEncoding.TailProjection.endpoint_width,
    `QLDPCEncoding.TailProjection.realizedTailPass,
    `QLDPCEncoding.BinaryAddress.subtractBits_spec,
    `QLDPCEncoding.FastLine.NumericRows.Shift.formulas,
    `QLDPCEncoding.FastLine.NumericRows.recordPrice_covers,
    `QLDPCEncoding.FastLine.NumericRows.WellFormed.seed,
    `QLDPCEncoding.FastLine.NumericRows.WellFormed.recurse,
    `QLDPCEncoding.FastLine.NumericRows.WellFormed.reindex,
    `QLDPCEncoding.FastLine.NumericRows.WellFormed.lift,
    `QLDPCEncoding.FastLine.NumericRows.seedShifts_le,
    `QLDPCEncoding.FastLine.NumericRows.recursiveShifts_le,
    `QLDPCEncoding.BinaryAddress.readPort_spec,
    `QLDPCEncoding.AddressOps.Edge.packPort_spec,
    `QLDPCEncoding.AddressOps.Edge.portProgram_spec,
    `QLDPCEncoding.FastLine.NumericRows.emitFrom_charged,
    `QLDPCEncoding.AdditiveFFT.KeyBlock.joinBits_spec,
    `QLDPCEncoding.AdditiveFFT.KeyBlock.appendBits_spec,
    `QLDPCEncoding.AdditiveFFT.KeyBlock.productBits_spec,
    `QLDPCEncoding.AddressOps.Edge.portCharge,
    `QLDPCEncoding.AddressOps.Edge.backwardPort_spec,
    `QLDPCEncoding.FastLine.NumericRows.translationWords_spec,
    `QLDPCEncoding.FastLine.NumericRows.productBudget,
    `QLDPCEncoding.AdditiveFFT.CompiledTree.cachedPrepare_eq,
    `QLDPCEncoding.AdditiveFFT.CompiledTree.cachedReturn_eq,
    `QLDPCEncoding.AdditiveFFT.CompiledTree.Matches.passWork_le,
    `QLDPCEncoding.AdditiveFFT.passPlan_le,
    `QLDPCEncoding.AdditiveFFT.EvalTree.intervalBanks,
    `QLDPCEncoding.AdditiveFFT.EvalTree.scratchKey_spec,
    `QLDPCEncoding.AdditiveFFT.boundaryNumber,
    `QLDPCEncoding.AdditiveFFT.boundaryOffsets,
    `QLDPCEncoding.AdditiveFFT.boundaryPair,
    `QLDPCEncoding.AdditiveFFT.queryBoundary_spec,
    `QLDPCEncoding.AdditiveFFT.generatedRestoreVisits,
    `QLDPCEncoding.AdditiveFFT.EvalTree.restoreBudget,
    `QLDPCEncoding.AdditiveFFT.treePrepareWords,
    `QLDPCEncoding.AdditiveFFT.forestWords,
    `QLDPCEncoding.AdditiveFFT.EvalTree.sliceWords,
    `QLDPCEncoding.TailProjection.coordinateWords,
    `QLDPCEncoding.AdditiveFFT.treeScratchWords,
    `QLDPCEncoding.AdditiveFFT.EvalTree.planTags,
    `QLDPCEncoding.BinaryAddress.scratchWord_spec,
    `QLDPCEncoding.AdditiveFFT.portRequests_keys,
    `QLDPCEncoding.AdditiveFFT.EvalTree.BankBatch.readKey_spec,
    `QLDPCEncoding.AdditiveFFT.EvalTree.streamPlan,
    `QLDPCEncoding.FastLine.middleWork_le,
    `QLDPCEncoding.TailEvaluation.inputPool_spec,
    `QLDPCEncoding.FastLine.NumericRows.poolBudget_spec,
    `QLDPCEncoding.TailEvaluation.siteStream_spec,
    `QLDPCEncoding.FastLine.matrixStream_spec,
    `QLDPCEncoding.TailProjection.StageMoves.transpose_work,
    `QLDPCEncoding.TailProjection.StageMoves.rank_work,
    `QLDPCEncoding.TailProjection.StageMoves.upper_work,
    `QLDPCEncoding.TailProjection.StageMoves.coordinateCost_spec,
    `QLDPCEncoding.TailProjection.StageMoves.emit_spec,
    `QLDPCEncoding.FastLine.NumericRows.supportTrace_spec,
    `QLDPCEncoding.AdditiveFFT.accessPlan_spec,
    `QLDPCEncoding.AdditiveFFT.VisitIndex.Reader.localLabels_spec,
    `QLDPCEncoding.AdditiveFFT.VisitIndex.prefixQuery_spec,
    `QLDPCEncoding.AdditiveFFT.tableCost_le,
    `QLDPCEncoding.AdditiveFFT.outputQuery_spec,
    `QLDPCEncoding.AdditiveFFT.outputTables_le,
    `QLDPCEncoding.AdditiveFFT.pricedAccess_of_bound,
    `QLDPCEncoding.AdditiveFFT.LayerStream.fetch_spec,
    `QLDPCEncoding.AdditiveFFT.LayerStream.stream_value,
    `QLDPCEncoding.AdditiveFFT.LayerStream.stream_work,
    `QLDPCEncoding.AdditiveFFT.LayerStream.weave_eq,
    `QLDPCEncoding.AdditiveFFT.LayerStream.weave_work,
    `QLDPCEncoding.AdditiveFFT.LayerStream.build_eq,
    `QLDPCEncoding.AdditiveFFT.LayerStream.build_work,
    `QLDPCEncoding.AdditiveFFT.LayerStream.classes_spec,
    `QLDPCEncoding.AdditiveFFT.LayerStream.peeled_eq,
    `QLDPCEncoding.AdditiveFFT.LayerStream.peeled_work,
    `QLDPCEncoding.AdditiveFFT.LayerStream.merge_spec,
    `QLDPCEncoding.AdditiveFFT.LayerStream.node_spec,
    `QLDPCEncoding.AdditiveFFT.LayerStream.fits_spec,
    `QLDPCEncoding.AdditiveFFT.LayerStream.mergedTree_spec,
    `QLDPCEncoding.AdditiveFFT.LayerStream.assembly_le,
    `QLDPCEncoding.AdditiveFFT.LayerStream.stage_eq,
    `QLDPCEncoding.AdditiveFFT.LayerStream.stage_budget,
    `QLDPCEncoding.AdditiveFFT.LayerStream.level_spec,
    `QLDPCEncoding.AdditiveFFT.LayerStream.plan_spec,
    `QLDPCEncoding.AdditiveFFT.TaskTape.blocks_spec,
    `QLDPCEncoding.AdditiveFFT.TaskTape.grow_spec,
    `QLDPCEncoding.AdditiveFFT.TaskTape.groups_spec,
    `QLDPCEncoding.AdditiveFFT.TaskTape.group_bounds,
    `QLDPCEncoding.AdditiveFFT.TaskTape.lanes_spec,
    `QLDPCEncoding.AdditiveFFT.TaskTape.lanes_work,
    `QLDPCEncoding.AdditiveFFT.TaskTape.run_eq,
    `QLDPCEncoding.AdditiveFFT.TaskTape.run_work,
    `QLDPCEncoding.AdditiveFFT.TaskTape.tree_spec,
    `QLDPCEncoding.AdditiveFFT.TaskTape.plan_spec,
    `QLDPCEncoding.AdditiveFFT.degreeSchedule_spec,
    `QLDPCEncoding.AdditiveFFT.degreeTables_spec,
    `QLDPCEncoding.AdditiveFFT.degreeBudget_le,
    `QLDPCEncoding.AdditiveFFT.residualVariables_spec,
    `QLDPCEncoding.AdditiveFFT.directoryWork_le,
    `QLDPCEncoding.AdditiveFFT.degreeAccess,
    `QLDPCEncoding.AdditiveFFT.DegreeCache.cache_eq,
    `QLDPCEncoding.AdditiveFFT.readClasses_spec,
    `QLDPCEncoding.AdditiveFFT.fieldPass_spec,
    `QLDPCEncoding.AdditiveFFT.maskWord_spec,
    `QLDPCEncoding.AdditiveFFT.extendMask_spec,
    `QLDPCEncoding.AdditiveFFT.supportWord_spec,
    `QLDPCEncoding.AdditiveFFT.supportWords_spec,
    `QLDPCEncoding.AdditiveFFT.supportWords_work,
    `QLDPCEncoding.AdditiveFFT.ScratchWords.binaryChannels,
    `QLDPCEncoding.TailProjection.tailFields,
    `QLDPCEncoding.AddressOps.Edge.checkedTrace,
    `QLDPCEncoding.AddressLevel.Recipe.trace_run,
    `QLDPCEncoding.AddressLevel.Recipe.pivot_trace,
    `QLDPCEncoding.AddressLevel.Recipe.listing_trace,
    `QLDPCEncoding.AddressLevel.Recipe.pricedListing_limit,
    `QLDPCEncoding.AdditiveFFT.VisitIndex.resolve_eq,
    `QLDPCEncoding.AdditiveFFT.VisitIndex.labels_eq,
    `QLDPCEncoding.AdditiveFFT.compileIndexed_eq,
    `QLDPCEncoding.AdditiveFFT.EvalTree.slicedIndexed_eq,
    `QLDPCEncoding.TailEvaluation.maskPath_spec,
    `QLDPCEncoding.TailEvaluation.channelRead_spec,
    `QLDPCEncoding.TailEvaluation.channelCharge_covers,
    `QLDPCEncoding.TailEvaluation.channelCharge_le,
    `QLDPCEncoding.TailEvaluation.BitStore.read_put,
    `QLDPCEncoding.TailEvaluation.BitStore.vector_load,
    `QLDPCEncoding.TailEvaluation.BitStore.run_spec,
    `QLDPCEncoding.TailEvaluation.indexedPass_spec,
    `QLDPCEncoding.TailEvaluation.indexedPass_hit,
    `QLDPCEncoding.InverseListing.numericTables_lookup,
    `QLDPCEncoding.InverseListing.numericConstants_spec,
    `QLDPCEncoding.TailProjection.tableLookup_eq,
    `QLDPCEncoding.TailProjection.tables_work,
    `QLDPCEncoding.AddressLevel.hadamards_spec,
    `QLDPCEncoding.AddressLevel.faceRecords_indices,
    `QLDPCEncoding.AddressLevel.faceRecords_work,
    `QLDPCEncoding.AddressLevel.Recipe.output_spec,
    `QLDPCEncoding.AddressLevel.Recipe.serialization_bound,
    `QLDPCEncoding.SparseReadout.routePlaced_spec,
    `QLDPCEncoding.SparseReadout.scheduleCost_le,
    `QLDPCEncoding.PivotPattern.numericFace_spec,
    `QLDPCEncoding.AddressLevel.Recipe.Bundle.routedEncode_spec,
    `QLDPCEncoding.AddressLevel.Recipe.routedOutput_spec,
    `QLDPCEncoding.TailProjection.tail_layers_visits,
    `QLDPCEncoding.FastLine.kernel_visits,
    `QLDPCEncoding.AddressLevel.Recipe.layers_directory,
    `QLDPCEncoding.AddressLevel.Recipe.both_visits,
    `QLDPCEncoding.AddressLevel.Recipe.routing_cost,
    `QLDPCEncoding.TailProjection.tail_layers_space,
    `QLDPCEncoding.FastLine.kernel_space,
    `QLDPCEncoding.AdditiveFFT.labelLookup_spec,
    `QLDPCEncoding.TailProjection.middleEndpoints_spec,
    `QLDPCEncoding.TailProjection.coordinatesAt_eq,
    `QLDPCEncoding.FastLine.dualCutoff_eq,
    `QLDPCEncoding.TailProjection.tailEndpoints_spec,
    `QLDPCEncoding.TailProjection.numericTail_spec,
    `QLDPCEncoding.FastLine.NumericRows.assemble_spec,
    `QLDPCEncoding.FastLine.cutoff_eq,
    `QLDPCEncoding.FastLine.cutoffCost_le,
    `QLDPCEncoding.AddressLevel.Recipe.pivot_width,
    `QLDPCEncoding.FastLine.NumericRows.recurse_extent,
    `QLDPCEncoding.FastLine.NumericRows.volume_lift,
    `QLDPCEncoding.FastLine.NumericRows.emitAssembly_spec,
    `QLDPCEncoding.FastLine.NumericRows.volume_dyadic,
    `QLDPCEncoding.FastLine.endpointKernel_spec,
    `QLDPCEncoding.AddressOps.Edge.checkedCompile,
    `QLDPCEncoding.AddressLevel.Recipe.endpointCall_spec,
    `QLDPCEncoding.AddressLevel.Recipe.pivotEndpoints_spec,
    `QLDPCEncoding.SparseReadout.readoutKeys_eq,
    `QLDPCEncoding.PivotPattern.keyFace_eq,
    `QLDPCEncoding.PivotPattern.face_size,
    `QLDPCEncoding.AddressLevel.Recipe.keyEncoder_spec,
    `QLDPCEncoding.AddressLevel.Recipe.keyOutput_spec,
    `QLDPCEncoding.AddressLevel.Recipe.key_scale,
    `QLDPCEncoding.SparseReadout.routeDirectory_eq,
    `QLDPCEncoding.AddressLevel.Recipe.digitStreams_limit,
    `QLDPCEncoding.BitListing.joinStreams_spec,
    `QLDPCEncoding.AddressLevel.GroupEnumeration.siteOutput_le,
    `QLDPCEncoding.AddressLevel.Recipe.joinedListing_spec,
    `QLDPCEncoding.AddressLevel.Recipe.joinedListing_limit,
    `QLDPCEncoding.InverseListing.measuredColumns_bound,
    `QLDPCEncoding.InverseListing.batchedScan_spec,
    `QLDPCEncoding.InverseListing.translationBudget_bound,
    `QLDPCEncoding.FastLine.NumericRows.scanTranslations_spec,
    `QLDPCEncoding.FastLine.NumericRows.liftLayer_visits,
    `QLDPCEncoding.TailEvaluation.rankBlock_spec,
    `QLDPCEncoding.TailEvaluation.rankPool_spec,
    `QLDPCEncoding.TailEvaluation.cachedSites_eq,
    `QLDPCEncoding.TailEvaluation.cachedSites_work,
    `QLDPCEncoding.TailEvaluation.sitesBudget_le,
    `QLDPCEncoding.TailProjection.productFrom_eq,
    `QLDPCEncoding.TailProjection.highFrom_eq,
    `QLDPCEncoding.FastLine.siteCharge_covers,
    `QLDPCEncoding.FastLine.rankCharge_le,
    `QLDPCEncoding.FastLine.stepCharge_le,
    `QLDPCEncoding.FastLine.stepCharge_covers,
    `QLDPCEncoding.AddressOps.Edge.forwardAt_spec,
    `QLDPCEncoding.AddressOps.Edge.backwardAt_spec,
    `QLDPCEncoding.AddressOps.Edge.meteredLayout_eq,
    `QLDPCEncoding.FastLine.forwardCharge_le,
    `QLDPCEncoding.FastLine.backwardCharge_le,
    `QLDPCEncoding.AddressLevel.Recipe.priced_key_scale,
    `QLDPCEncoding.AddressOps.Edge.coefficientScan_spec,
    `QLDPCEncoding.AddressLevel.Recipe.issuedMeter_bound,
    `QLDPCEncoding.AddressLevel.Recipe.issuedMeter_step,
    `QLDPCEncoding.AddressLevel.Meter.catalogAction_spec,
    `QLDPCEncoding.AddressLevel.Recipe.both_space,
    `QLDPCEncoding.SparseReadout.tags_width,
    `QLDPCEncoding.AddressLevel.Recipe.routing_with_width,
    `QLDPCEncoding.AddressLevel.Recipe.routing_scale,
    `QLDPCEncoding.AddressLevel.Recipe.routedOutput_limit,
    `QLDPCEncoding.AddressLevel.Recipe.digitOutput_bound,
    `QLDPCEncoding.AddressLevel.GroupDigits.schedule_digits,
    `QLDPCEncoding.AddressLevel.Recipe.Bundle.encode_spec,
    `QLDPCEncoding.PivotPattern.faceSchedule_spec,
    `QLDPCEncoding.nativeFromSchedule,
    `QLDPCEncoding.AddressBlocks.runDecoded,
    `QLDPCEncoding.FastLine.invert_spec,
    `QLDPCEncoding.FastLine.estimatePivot,
    `QLDPCEncoding.FastLine.Call.measure,
    `QLDPCEncoding.AddressBlocks.down_length,
    `QLDPCEncoding.AddressOps.Edge.estimate,
    `QLDPCEncoding.PivotPattern.shifts_spec,
    `QLDPCEncoding.AddressOps.Edge.program_spec,
    `QLDPCEncoding.AddressOps.Edge.binarySplit,
    `QLDPCEncoding.AddressOps.Edge.maskProduct,
    `QLDPCEncoding.AddressOps.Edge.binarySquare,
    `QLDPCEncoding.AddressOps.rightCoordinates,
    `QLDPCEncoding.FastLine.layoutIssued,
    `QLDPCEncoding.FastLine.kernelIssued,
    `QLDPCEncoding.FastLine.generatedBranches,
    `QLDPCEncoding.FastLine.sparseRows_spec,
    `QLDPCEncoding.FastLine.lineInversion,
    `QLDPCEncoding.FastLine.nextReady,
    `QLDPCEncoding.FastLine.pivotCircuit,
    `QLDPCEncoding.FastLine.realizedKernel,
    `QLDPCEncoding.FastLine.recursiveCircuit,
    `QLDPCEncoding.FreeSeed.Arithmetic.length_pack,
    `QLDPCEncoding.FreeSeed.Arithmetic.pack_equal,
    `QLDPCEncoding.FreeSeed.Arithmetic.product_correct,
    `QLDPCEncoding.FreeSeed.Arithmetic.search_seed,
    `QLDPCEncoding.FreeSeed.Arithmetic.seedScan,
    `QLDPCEncoding.FreeSeed.Arithmetic.seedTable,
    `QLDPCEncoding.FreeSeed.Arithmetic.fromLevel_spec,
    `QLDPCEncoding.FreeSeed.Arithmetic.index_spec,
    `QLDPCEncoding.FreeSeed.Arithmetic.inverse_spec,
    `QLDPCEncoding.FreeSeed.Arithmetic.work_bound,
    `QLDPCEncoding.FreeSeed.familyOfKazhdanPair,
    `QLDPCEncoding.FreeSeed.mainFamily,
    `QLDPCEncoding.FreeSeed.period,
    `QLDPCEncoding.FreeSeed.permutationGap,
    `QLDPCEncoding.FreeSeed.size,
    `QLDPCEncoding.FreeSeed.transferGap,
    `QLDPCEncoding.InverseListing.inverseCoefficients,
    `QLDPCEncoding.InverseListing.fromColumns,
    `QLDPCEncoding.InverseListing.nativeColumns,
    `QLDPCEncoding.IteratedBooleanCircuit.size,
    `QLDPCEncoding.NativeNormalization.column_slice_basis,
    `QLDPCEncoding.NativeNormalization.encode_range_literal,
    `QLDPCEncoding.NativeNormalization.nativeGibbs_labelled,
    `QLDPCEncoding.NativeNormalization.nativeSector_multiplicity,
    `QLDPCEncoding.NativeNormalization.row_slice_basis,
    `QLDPCEncoding.OrderedNativeChecks.emitX_spec,
    `QLDPCEncoding.OrderedNativeChecks.emitZ_spec,
    `QLDPCEncoding.OrderedNativeChecks.incidenceCount,
    `QLDPCEncoding.OrderedTranslationGates.decoded_edges_perm,
    `QLDPCEncoding.OrderedTranslationGates.decoded_readEdges_perm,
    `QLDPCEncoding.OrderedTranslationGates.length_edges,
    `QLDPCEncoding.OrderedTranslationTerms.length_terms_le,
    `QLDPCEncoding.OrderedTranslationTerms.load_terms_perm,
    `QLDPCEncoding.PairedLabels.leftOrientation_symm,
    `QLDPCEncoding.PairedLabels.rightOrientation_symm,
    `QLDPCEncoding.SeedEnumeration.seedOrder,
    `QLDPCEncoding.SingleSyndrome.rightInverse_density,
    `QLDPCEncoding.DecoderLowerBound.css_query_lower_bound,
    `QLDPCEncoding.DecoderLowerBound.css_circuit_lower_bound,
    `QLDPCEncoding.cssColdGibbsDepth,
    `QLDPCEncoding.uniformCheckGap_eq_checkSectorGap,
    `QLDPCEncoding.CSSEncoderExtension.extends_encoder,
    `QLDPCEncoding.CSSEncoderExtension.diagonalizes,
    `QLDPCEncoding.CSSEncoderExtension.conjugates_checks,
    `QLDPCEncoding.CSSEncoderExtension.exists_extensionStages,
    `QLDPCEncoding.CSSEncoderExtension.writer_resource_bounds,
    `QLDPCEncoding.encoder_distance_le_arity_pow_depth,
    `QLDPCEncoding.AdditiveFFT.InitialEmission.emit_work,
    `QLDPCEncoding.AdditiveFFT.InitialEmission.join_spec,
    `QLDPCEncoding.SystematicNativePivot.splitWires_input,
    `QLDPCEncoding.SystematicNativePivot.splitWires_pivot,
    `QLDPCEncoding.TableStep.batch,
    `QLDPCEncoding.TableStep.both,
    `QLDPCEncoding.TableStep.finish,
    `QLDPCEncoding.TailEvaluation.batchCount,
    `QLDPCEncoding.TailEvaluation.classes,
    `QLDPCEncoding.TailEvaluation.coefficientCost,
    `QLDPCEncoding.TailEvaluation.complement,
    `QLDPCEncoding.TailEvaluation.directVolume,
    `QLDPCEncoding.TailEvaluation.intervalDecay,
    `QLDPCEncoding.TailEvaluation.lowerTail,
    `QLDPCEncoding.TailEvaluation.manuscriptDepth,
    `QLDPCEncoding.TailEvaluation.paddedVolume,
    `QLDPCEncoding.TailEvaluation.remainingGap,
    `QLDPCEncoding.TailEvaluation.rowCap,
    `QLDPCEncoding.TailEvaluation.slicedCap,
    `QLDPCEncoding.TailEvaluation.slicedVolume,
    `QLDPCEncoding.TailEvaluation.split,
    `QLDPCEncoding.TailEvaluation.upperTail,
    `QLDPCEncoding.TailProjection.expansion,
    `QLDPCEncoding.TailProjection.rankedSolve,
    `QLDPCEncoding.TailEvaluation.zetaRows_spec,
    `QLDPCEncoding.TailEvaluation.rankMatrix_spec,
    `QLDPCEncoding.TailProjection.productRows_spec,
    `QLDPCEncoding.TailProjection.coordinate,
    `QLDPCEncoding.TailProjection.tailSolve,
    `QLDPCEncoding.Tanner.HasNativeJointRecovery.corrects_exact,
    `QLDPCEncoding.Tanner.LineWords.leftWeight_le_parallel_add,
    `QLDPCEncoding.Tanner.LineWords.rightWeight_le_parallel_add,
    `QLDPCEncoding.Tanner.LineWords.wordOnColor_and_parity_of_corners,
    `QLDPCEncoding.Tanner.descendWorklist_visits_eq,
    `QLDPCEncoding.Tanner.exists_uniform_nativeJointRecovery,
    `QLDPCEncoding.Tanner.jointRecoveryCoefficient_pos,
    `QLDPCEncoding.Tanner.nativeXParallelCircuit_bounds,
    `QLDPCEncoding.Tanner.nativeZParallelCircuit_bounds,
    `QLDPCEncoding.Tanner.native_distance_of_product_expansion,
    `QLDPCEncoding.TowerCost.borrowFits,
    `QLDPCEncoding.TowerCost.evaluationCost,
    `QLDPCEncoding.TowerCost.exponent,
    `QLDPCEncoding.augmentationWord_eq_sum_of_words,
    `QLDPCEncoding.bankRound_apply,
    `QLDPCEncoding.bankRound_symm_apply,
    `QLDPCEncoding.card_fixed_productKernel_bound,
    `QLDPCEncoding.cayleyEdgeEvaluations_span,
    `QLDPCEncoding.coherentThermalInput_logical_probability,
    `QLDPCEncoding.coherentThermalInput_on_ket,
    `QLDPCEncoding.coherent_comp,
    `QLDPCEncoding.coherent_reference_ext,
    `QLDPCEncoding.computedPauliPairs_disjoint,
    `QLDPCEncoding.cosetAddressEquiv_apply,
    `QLDPCEncoding.cosetCoefficients_coeff,
    `QLDPCEncoding.cssReducedWeight_eq_generated,
    `QLDPCEncoding.exists_css_boundedArityCircuit_thermal_depth_bound,
    `QLDPCEncoding.exists_expanding_elementary_extensions_of_rayleigh,
    `QLDPCEncoding.exists_nativeCodeFamily_of_seeds,
    `QLDPCEncoding.exists_paired_power_norm,
    `QLDPCEncoding.exists_uniform_systematicPivots,
    `QLDPCEncoding.fullRankRowSpaceEquiv_fst,
    `QLDPCEncoding.gibbsInputPurification_normSq,
    `QLDPCEncoding.gibbsRotation_unitary,
    `QLDPCEncoding.gibbs_syndrome_bernoulli,
    `QLDPCEncoding.independentNativeChecks,
    `QLDPCEncoding.lineOfCoefficients_apply,
    `QLDPCEncoding.listingExponent,
    `QLDPCEncoding.nativeColdGibbsDepthLowerBound,
    `QLDPCEncoding.nativeCombinedDegree,
    `QLDPCEncoding.nativeFromFastLines,
    `QLDPCEncoding.nativeSyndromeUnitary_diagonalizes,
    `QLDPCEncoding.nativeSyndrome_write_erase,
    `QLDPCEncoding.oneQubitProductBasis_pure_isIndependent,
    `QLDPCEncoding.pairedEndpointStack_manuscript_failure_bound,
    `QLDPCEncoding.pivotProjection_mul,
    `QLDPCEncoding.reverseAddress_symm_apply,
    `QLDPCEncoding.reverseEncoder,
    `QLDPCEncoding.rightEndpoint_rank_iff,
    `QLDPCEncoding.rightRegularLineUnit_symm_toLinearMap,
    `QLDPCEncoding.rightRegularLineUnit_toLinearMap,
    `QLDPCEncoding.AdditiveFFT.Suffix.activeMasks_spec,
    `QLDPCEncoding.AdditiveFFT.Suffix.coefficientCircuit,
    `QLDPCEncoding.RowMap.numberedMap_cost,
    `QLDPCEncoding.TailEvaluation.numberedTransform_spec,
    `QLDPCEncoding.AddressLevel.recoverRows,
    `QLDPCEncoding.AddressLevel.Listed.streamed,
    `QLDPCEncoding.OrderedNativeChecks.products_eq,
    `QLDPCEncoding.AdditiveFFT.treeDirectory,
    `QLDPCEncoding.AdditiveFFT.forestDirectory,
    `QLDPCEncoding.AdditiveFFT.combinedBudget,
    `QLDPCEncoding.AdditiveFFT.exportSorted_spec,
    `QLDPCEncoding.AdditiveFFT.exportEvaluation,
    `QLDPCEncoding.scheduleBounds,
    `QLDPCEncoding.scheduledGibbsFromWriter,
    `QLDPCEncoding.stageEncoder,
    `QLDPCEncoding.stageGibbs,
    `QLDPCEncoding.stageWriter,
    `QLDPCEncoding.syndromeUnitary_diagonalizes]
  for result in results do
    unless (← getEnv).contains result do
      throwError "Missing manuscript declaration {result}."
  let mut audited : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    if root.isPrefixOf name then
      let axioms ← collectAxioms name
      let extra := axioms.filter (fun dependency => !allowed.contains dependency)
      unless extra.isEmpty do
        throwError "{name} uses unexpected axioms {extra}"
      audited := audited + 1
  if audited = 0 then
    throwError "No declarations found in {root}."
  logInfo m!"Audited {audited} declarations in {root}."
