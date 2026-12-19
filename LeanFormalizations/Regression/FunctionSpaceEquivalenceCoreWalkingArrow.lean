module

import LeanFormalizations.Quasicategories.FunctionSpaceEquivalenceCore
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

open CategoryTheory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial MonoidalCategory

namespace LeanFormalizations.Quasicategories

private abbrev I : SSet.{0} := Δ[1]
private abbrev Q : SSet.{0} := nerve (Fin 2)
private abbrev vertex (a : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm a

private theorem maxMonotone :
    Monotone (fun p : ULift.{0} (Fin 2 × Fin 2) => max p.down.1 p.down.2) := by
  intro p q hpq
  exact max_le_max hpq.1 hpq.2

-- The square (a,t) ↦ max a t represents the nonconstant diagram id_[1]
-- moving to the constant diagram 1. Its two vertical edges are different.
private noncomputable def maxSquare : I ⊗ I ⟶ Q :=
  (prodStdSimplex.isoNerve.{0} 1 1).hom ≫ nerveMap maxMonotone.functor

private noncomputable def movingDiagram : I ⟶ (ihom I).obj Q := curry maxSquare

private noncomputable def diagramEdge : ((ihom I).obj Q) _⦋1⦌ :=
  yonedaEquiv movingDiagram

private noncomputable abbrev evalAt (a : Fin 2) : (ihom I).obj Q ⟶ Q :=
  PointwiseIsomorphisms.evaluation I Q (vertex a)

private theorem movingAtVertex (a : Fin 2) :
    movingDiagram ≫ evalAt a = lift (SSet.const (vertex a)) (𝟙 I) ≫ maxSquare := by
  rw [evalAt, PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift,
    SSet.comp_const, Category.comp_id]
  have hLift : lift (SSet.const (vertex a)) movingDiagram =
      lift (SSet.const (vertex a)) (𝟙 I) ≫ (I ◁ movingDiagram) := by
    rw [lift_whiskerLeft, Category.id_comp]
  rw [hLift, Category.assoc, ← uncurry_eq, movingDiagram, uncurry_curry]

private theorem evaluationObject (a j : Fin 2) :
    ((evalAt a).app (op ⦋1⦌) diagramEdge).obj j = max a j := by
  rw [diagramEdge, ← yonedaEquiv_comp, movingAtVertex]
  rfl

private abbrev fwd : Q _⦋1⦌ :=
  (nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))).edge

private theorem evaluationZero :
    (evalAt 0).app (op ⦋1⦌) diagramEdge = fwd := by
  apply nerve.ext_of_isThin
  funext j
  rw [evaluationObject]
  fin_cases j <;> rfl

private theorem evaluationOne :
    (evalAt 1).app (op ⦋1⦌) diagramEdge = (nerve.edgeMk (𝟙 (1 : Fin 2))).edge := by
  apply nerve.ext_of_isThin
  funext j
  rw [evaluationObject]
  fin_cases j <;> rfl

-- Checking only the last vertex would accept this natural transformation.
-- The first equality of Cisinski 3.5.12 instead intersects both preimages.
private theorem walkingArrowChecksBothVertices :
    (evalAt 1).app (op ⦋1⦌) diagramEdge ∈ (equivalenceCore Q).obj (op ⦋1⦌) ∧
      diagramEdge ∉ (equivalenceCore ((ihom I).obj Q)).obj (op ⦋1⦌) := by
  constructor
  · rw [evaluationOne, nerve.edgeMk_id]
    exact edge_mem_equivalenceCore_iff.mpr
      ⟨(Edge.InvStruct.invStructId (nerveEquiv.symm (1 : Fin 2))).ofEq rfl⟩
  · intro h
    have hall : ∀ b : I _⦋0⦌,
        (PointwiseIsomorphisms.evaluation I Q b).app (op ⦋1⦌) diagramEdge ∈
          (equivalenceCore Q).obj (op ⦋1⦌) := by
      simpa only [equivalenceCore_ihom_eq_iInf_evaluation_preimage,
        Subfunctor.iInf_obj, Set.mem_iInter, Subcomplex.preimage_obj, Set.mem_preimage] using h
    have hzero := hall (vertex 0)
    change (evalAt 0).app (op ⦋1⦌) diagramEdge ∈ (equivalenceCore Q).obj (op ⦋1⦌) at hzero
    rw [evaluationZero] at hzero
    obtain ⟨i⟩ := edge_mem_equivalenceCore_iff.mp hzero
    let j : (nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))).InvStruct := i.ofEq rfl
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv j.inv))

end LeanFormalizations.Quasicategories
