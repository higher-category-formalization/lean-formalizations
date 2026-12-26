module

import LeanFormalizations.InfinityCosmos.ReverseAdjunctionTrace
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Exchanging the two horns, with a groupoid orientation test

The [nerve edges and composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L249)
are by Joël Riou (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace LeanFormalizations.ReverseAdjunctionTraceTests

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
    (x : (extensions (omega f g η ε α)) _⦋0⦌)
    (y : (extensions (tau f g η ε β)) _⦋0⦌) :
    let s := omega f g η ε α
    let t := tau f g η ε β
    let m := E.map Y Y
    HasSimplicialHomotopyInverse (postConnecting s t x y m) ∧
      HasSimplicialHomotopyInverse (postConnecting t s y x m) ∧
      ∃ u H D, Reverses s t x y (𝟙 _) u H D ∧
        Reverses (s.post m) (t.post m) ((postSide s m).app _ x) ((postSide t m).app _ y)
          (postConnecting s t x y m) (u ≫ postConnecting t s y x m)
          (H ≫ jointMap t s m) (D ≫ postMiddle m _) := by
  intro s t m
  have he := coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y
  obtain ⟨u, _, H, D, _, _, h, _⟩ := reverse_trace f g η ε α β x y
  refine ⟨postConnecting_inverse s t x y m he, postConnecting_inverse t s y x m he,
    u, H, D, h, ?_⟩
  simpa only [Category.id_comp] using h.post m

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

/-- Exercise both path spaces on an actual joint solution. -/
theorem walkingArrow :
    ∃ (r : RightFiller i i (Identity.unit A) (Identity.counit A))
      (l : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (z : (tetrahedra i i (Identity.unit A) (Identity.counit A) r l) _⦋0⦌),
      let s := omega i i (Identity.unit A) (Identity.counit A) r
      let t := tau i i (Identity.unit A) (Identity.counit A) l
      let x := (first s t).app _ z
      let y := (second s t).app _ z
      Nonempty ((paths s t x y) _⦋0⦌) ∧
      Nonempty ((paths t s y x) _⦋0⦌) ∧
      ∃ f : paths s t x y ⟶ paths t s y x, HasSimplicialHomotopyInverse f := by
  obtain ⟨r, l, _, _, ⟨z⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  refine ⟨r, l, z, ?_⟩
  intro s t x y
  obtain ⟨k, _⟩ := (path_span s t x y).2.2.1
  let w := (k ≫ trace s t x y).app _ z
  obtain ⟨a, v, _, _, _, _, h⟩ := exchange_paths s t x y
  exact ⟨⟨w⟩, ⟨(v ≫ trace t s y x).app _ w⟩, _, h⟩

/-- At any vertex, every observation in a groupoid sends the two
oriented traces to mutually inverse arrows. -/
theorem order {Q K : SSet.{0}} {b : (∂Δ[2] : SSet) ⟶ Q} {s t : Side b}
    {x : (extensions s) _⦋0⦌} {y : (extensions t) _⦋0⦌}
    {a : K ⟶ connecting s t x y} {r : K ⟶ connecting t s y x}
    {H : Δ[1] ⊗ K ⟶ joint t s} {D : Δ[2] ⊗ K ⟶ middle b}
    (h : Reverses s t x y a r H D) (k : K _⦋0⦌)
    {G : Type} [Groupoid G] (m : middle b ⟶ nerve G) :
    let u := cylinderMappingFiberVertexEquiv _ _ ((a ≫ trace s t x y).app _ k)
    let v := cylinderMappingFiberVertexEquiv _ _ ((r ≫ trace t s y x).app _ k)
    nerve.homEquiv (v.map m) = inv (nerve.homEquiv (u.map m)) := by
  intro u v
  have c : v.CompStruct u (Edge.id _) := by
    let j := K.unitHomEquiv.symm k
    refine Edge.CompStruct.mk (SSet.yonedaEquiv ((ρ_ _).inv ≫ Δ[2] ◁ j ≫ D)) ?_ ?_ ?_
    · rw [← stdSimplex.yonedaEquiv_δ_comp, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, h.edge01, vertexEdge_edge_eq, unitHomEquiv_symm_comp,
        cylinderMappingFiberHomEquiv_naturality _ _ (K.unitHomEquiv.symm k)]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, h.edge12, vertexEdge_edge_eq, unitHomEquiv_symm_comp,
        cylinderMappingFiberHomEquiv_naturality _ _ (K.unitHomEquiv.symm k)]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, rightUnitor_inv_naturality_assoc,
        ← whisker_exchange_assoc, h.edge02, comp_const, comp_const, ← idEdge_yoneda,
        Equiv.apply_symm_apply]
  apply (cancel_mono (nerve.homEquiv (u.map m))).mp
  rw [nerve.homEquiv_comp (c.map m), IsIso.inv_hom_id, Edge.map_id]
  exact nerve.homEquiv_id (C := G) _

end

end LeanFormalizations.ReverseAdjunctionTraceTests
