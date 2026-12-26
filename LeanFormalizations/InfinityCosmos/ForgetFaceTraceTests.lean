module

import LeanFormalizations.InfinityCosmos.ForgetFaceTrace
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Division on the coherent nerve and an inhabited adjunction span

The [nerve edges and composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L249)
are by Joël Riou (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace LeanFormalizations.ForgetFaceTraceTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

open JointTetrahedron PrescribedTriangle

theorem nerveComparison {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
    (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    (μ : (middle (rim (doubleWhisker f g η) (counitDiagonal f g ε) ε)) _⦋0⦌)
    (x : (extensions (omega f g η ε α)) _⦋0⦌)
    (y : (extensions (tau f g η ε β)) _⦋0⦌) :
    let s := omega f g η ε α
    let t := tau f g η ε β
    let m := E.map Y Y
    HasSimplicialHomotopyInverse (postPair s t μ x y m) ∧
      HasSimplicialHomotopyInverse (postConnecting s t x y m) ∧
      ∃ l H D, FaceDivision s t μ x y (𝟙 _) l H D ∧
        FaceDivision (s.post m) (t.post m) ((postMiddle m _).app _ μ)
          ((postSide s m).app _ x) ((postSide t m).app _ y) (postPair s t μ x y m)
          (l ≫ postConnecting s t x y m) (H ≫ jointMap s t m) (D ≫ postMiddle m _) := by
  intro s t m
  have he := coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y
  obtain ⟨l, H, D, h, _⟩ := forget_face_trace f g η ε α β μ x y
  refine ⟨postPair_inverse s t μ x y m he, postConnecting_inverse s t x y m he,
    l, H, D, h, ?_⟩
  simpa only [Category.id_comp] using h.post m

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

/-- The identity on the walking arrow supplies a real input to the
comparison, which also restricts along an interval parameter. -/
theorem walkingArrow :
    ∃ (r : RightFiller i i (Identity.unit A) (Identity.counit A))
      (l : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (z : (tetrahedra i i (Identity.unit A) (Identity.counit A) r l) _⦋0⦌),
      let s := omega i i (Identity.unit A) (Identity.counit A) r
      let t := tau i i (Identity.unit A) (Identity.counit A) l
      let μ := (common s t).app _ z
      let x := (first s t).app _ z
      let y := (second s t).app _ z
      ∃ (d : Δ[1] ⟶ liftedPair s t μ x y), ∃ w H D, FaceDivision s t μ x y d w H D := by
  obtain ⟨r, l, _, _, ⟨z⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  refine ⟨r, l, z, ?_⟩
  intro s t μ x y
  obtain ⟨v, _⟩ := atFace_inverse s t μ x y
  obtain ⟨a⟩ := (fixed_iff s t μ x y).mpr ⟨congrArg π₀.mk (ConcreteCategory.congr_hom
    (NatTrans.congr_app (common_first s t).symm _) z), rfl⟩
  obtain ⟨_, _, w, H, D, h, _⟩ := nerveComparison i i _ _ r l μ x y
  let d : Δ[1] ⟶ liftedPair s t μ x y := SSet.const a ≫ v
  exact ⟨_, _, _, _, h.reindex d⟩

/-- An independent orientation test. Under every groupoid-valued
observation of the common-face space the trace is literally u ≫ inv v. -/
theorem order {Q K : SSet.{0}} {b : (∂Δ[2] : SSet) ⟶ Q} {s t : Side b}
    {μ : (middle b) _⦋0⦌} {x : (extensions s) _⦋0⦌} {y : (extensions t) _⦋0⦌}
    {d : K ⟶ liftedPair s t μ x y} {l : K ⟶ connecting s t x y}
    {H : Δ[1] ⊗ K ⟶ joint s t} {D : Δ[2] ⊗ K ⟶ middle b}
    (h : FaceDivision s t μ x y d l H D) (k : K _⦋0⦌)
    {G : Type} [Groupoid G] (m : middle b ⟶ nerve G) :
    let w := cylinderMappingFiberVertexEquiv _ _ ((l ≫ trace s t x y).app _ k)
    let u := cylinderMappingFiberVertexEquiv _ _
      (((d ≫ CartesianMonoidalCategory.fst _ _) ≫ PathsToFiber.project (missing s) μ x).app _ k)
    let v := cylinderMappingFiberVertexEquiv _ _
      (((d ≫ CartesianMonoidalCategory.snd _ _) ≫ PathsToFiber.project (missing t) μ y).app _ k)
    nerve.homEquiv (w.map m) = nerve.homEquiv (u.map m) ≫ inv (nerve.homEquiv (v.map m)) := by
  intro w u v
  have c : w.CompStruct v u := by
    let j := K.unitHomEquiv.symm k
    refine Edge.CompStruct.mk (SSet.yonedaEquiv ((ρ_ _).inv ≫ Δ[2] ◁ j ≫ D)) ?_ ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, h.edge01, vertexEdge_edge_eq, unitHomEquiv_symm_comp,
        cylinderMappingFiberHomEquiv_naturality _ _ (K.unitHomEquiv.symm k)]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, h.edge12, vertexEdge_edge_eq, unitHomEquiv_symm_comp,
        cylinderMappingFiberHomEquiv_naturality _ _ (K.unitHomEquiv.symm k)]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, h.edge02, vertexEdge_edge_eq, unitHomEquiv_symm_comp,
        cylinderMappingFiberHomEquiv_naturality _ _ (K.unitHomEquiv.symm k)]
  rw [← nerve.homEquiv_comp (c.map m), Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end

end LeanFormalizations.ForgetFaceTraceTests
