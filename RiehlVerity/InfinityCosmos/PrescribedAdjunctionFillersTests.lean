module

import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Boundary checks for adjunction triangles

Read all six faces as simplices using the enriched whiskering maps directly.
Test realizability on the identity adjunction of the walking arrow.
-/

open CategoryTheory Enriched SimplicialCategory SSet
open scoped Simplicial Bicategory

universe v u

namespace LeanFormalizations.PrescribedAdjunctionFillersTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))

theorem faces (a : LeftFiller f g η ε) (b : RightFiller f g η ε) :
    ∃ (l : (sHom X Y) _⦋2⦌) (r : (sHom Y X) _⦋2⦌),
      (sHom X Y).δ 2 l = (eHomWhiskerLeft SSet.{v} X (show X ⟶ Y from f)).app _ η.edge ∧
      (sHom X Y).δ 0 l = (eHomWhiskerRight SSet.{v} (show X ⟶ Y from f) Y).app _ ε.edge ∧
      (sHom X Y).δ 1 l = (sHom X Y).σ 0 (homEquiv' X Y f) ∧
      (sHom Y X).δ 2 r = (eHomWhiskerRight SSet.{v} (show Y ⟶ X from g) X).app _ η.edge ∧
      (sHom Y X).δ 0 r = (eHomWhiskerLeft SSet.{v} Y (show Y ⟶ X from g)).app _ ε.edge ∧
      (sHom Y X).δ 1 r = (sHom Y X).σ 0 (homEquiv' Y X g) := by
  unfold LeftFiller at a
  unfold RightFiller at b
  have hf := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show X ⟶ Y from f))
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  have hg := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show Y ⟶ X from g))
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  refine ⟨a.simplex, b.simplex, a.d₂.trans ?_, a.d₀.trans ?_, a.d₁,
    b.d₂.trans ?_, b.d₀.trans ?_, b.d₁⟩
  · exact (horizontal_edge η (Edge.id (homEquiv' X Y f))).trans
      (congrArg (fun y ↦ (sHomComp X X Y).app _ (η.edge, y)) hf.symm)
  · exact (horizontal_edge (Edge.id (homEquiv' X Y f)) ε).trans
      (congrArg (fun x ↦ (sHomComp X Y Y).app _ (x, ε.edge)) hf.symm)
  · exact (horizontal_edge (Edge.id (homEquiv' Y X g)) η).trans
      (congrArg (fun x ↦ (sHomComp Y X X).app _ (x, η.edge)) hg.symm)
  · exact (horizontal_edge ε (Edge.id (homEquiv' Y X g))).trans
      (congrArg (fun y ↦ (sHomComp Y Y X).app _ (ε.edge, y)) hg.symm)

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem identityFillers :
    ∃ (e : (sHom A A).Edge (homEquiv' A A i) (homEquiv' A A (i ≫ i)))
      (d : (sHom A A).Edge (homEquiv' A A (i ≫ i)) (homEquiv' A A i)),
      Nonempty (LeftFiller i i e d × RightFiller i i e d) := by
  let := quasicategoryInfinityCosmos.functorSpaceQuasicategory A A
  let a := Bicategory.Adjunction.id (of A)
  obtain ⟨e, he⟩ := HomotopyTwoCategory.exists_edge a.unit
  obtain ⟨d, hd⟩ := HomotopyTwoCategory.exists_edge a.counit
  exact ⟨e, d, (exists_adjunction_iff i i e d).mp
    ⟨a, twoCellEquiv.injective (he.symm.trans (twoCellEquiv_edgeTwoCell e).symm),
      twoCellEquiv.injective (hd.symm.trans (twoCellEquiv_edgeTwoCell d).symm)⟩⟩

open MonoidalCategory in
/-- The actual fixed-edge space is inhabited on the walking-arrow example. -/
theorem identitySpaces :
    ∃ (e : (sHom A A).Edge (homEquiv' A A i) (homEquiv' A A (i ≫ i)))
      (d : (sHom A A).Edge (homEquiv' A A (i ≫ i)) (homEquiv' A A i)),
      (leftSpace i i e d ⊗ rightSpace i i e d).Nonempty := by
  obtain ⟨e, d, ⟨l, r⟩⟩ := identityFillers
  exact ⟨e, d, ⟨leftVertexEquiv i i e d l, rightVertexEquiv i i e d r⟩⟩

open Limits Quasicategories.PrescribedTriangle in
/-- A well-defined boundary with no filler. Its spine composes to the left
parallel arrow and its long edge is the right one. -/
theorem emptyParallel :
    let l := nerve.edgeMk WalkingParallelPairHom.left
    let d := nerve.edgeMk (𝟙 WalkingParallelPair.one)
    let r := nerve.edgeMk WalkingParallelPairHom.right
    IsEmpty ((space l d r) _⦋0⦌) := by
  intro l d r
  constructor
  intro z
  have h := (nerve.nonempty_compStruct_iff WalkingParallelPairHom.left
    (𝟙 WalkingParallelPair.one) WalkingParallelPairHom.right).mp
      ⟨(vertexEquiv l d r).symm z⟩
  rw [Category.comp_id] at h
  cases h

end

end LeanFormalizations.PrescribedAdjunctionFillersTests
