module

import LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Families for the coherent nerve and a missing vertex

The actual comparison maps both diagrams by the coherent nerve.
For the negative test, restriction along the inclusion of the empty
shape misses the unique vertex of the point.

The [nerve edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L186)
are by Joël Riou (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

namespace LeanFormalizations.JointTetrahedronFamiliesTests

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
    {K : SSet.{0}} (w : K ⟶ tetrahedra f g η ε α β) :
    let s := omega f g η ε α
    let t := tau f g η ε β
    let m := E.map Y Y
    HasSimplicialHomotopyInverse (jointMap s t m) ∧
    (diagramEquiv (s.post m) (t.post m) K (w ≫ jointMap s t m)).val =
      ((tetrahedraEquiv f g η ε α β K w).val.1 ≫ m,
        (tetrahedraEquiv f g η ε α β K w).val.2 ≫ m) :=
  ⟨compare_tetrahedra f g η ε α β _
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y),
    tetrahedraEquiv_post f g η ε α β w _⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

/-- An actual identity-adjunction family on the directed interval. -/
theorem interval :
    ∃ (r : RightFiller i i (Identity.unit A) (Identity.counit A))
      (l : LeftFiller i i (Identity.unit A) (Identity.counit A)),
      let s := omega i i (Identity.unit A) (Identity.counit A) r
      let t := tau i i (Identity.unit A) (Identity.counit A) l
      Nonempty (diagrams s t Δ[1]) ∧
      Nonempty (diagrams (s.post (E.map A A)) (t.post (E.map A A)) Δ[1]) := by
  obtain ⟨r, l, _, _, ⟨z⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  let w : Δ[1] ⟶ tetrahedra i i (Identity.unit A) (Identity.counit A) r l := SSet.const z
  exact ⟨r, l, ⟨unpack _ _ w⟩, ⟨unpack _ _ (w ≫ jointMap _ _ (E.map A A))⟩⟩

private abbrev N := nerve (Fin 2)
private abbrev j := initial.to (Δ[0] : SSet.{0})

/-- The noninvertible arrow 0 → 1 gives a family over the missing vertex.
Its restriction to the empty shape lies in the core automatically. -/
theorem missingVertex :
    ¬ IsPullback (underlying Δ[0] N) (extensionCoreRestriction j N)
      ((pre j).app N) (underlying _ N) := by
  intro h
  let a := nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  let e : (ihom Δ[0]).obj N ≅ N := pointCotensorNatIso.app N
  let w : Δ[1] ⟶ (ihom Δ[0]).obj N := SSet.yonedaEquiv.symm a.edge ≫ e.inv
  let d : Δ[1] ⟶ extensionCore (⊥_ SSet.{0}) N :=
    stdSimplex.isTerminalObj₀.from _ ≫ point _ _ (initial.to N)
  have hd : w ≫ (pre j).app N = d ≫ underlying _ N := by
    apply uncurry_injective
    exact (IsInitial.isInitialObj (tensorRight (Δ[1] : SSet.{0})) _ initialIsInitial).hom_ext _ _
  let k := h.lift w d hd
  have hk : k ≫ underlying Δ[0] N = w := h.lift_fst _ _ _
  have he : (k ≫ equivalenceCoreMap e.hom) ≫ (equivalenceCore N).ι =
      SSet.yonedaEquiv.symm a.edge := by
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc]
    change (k ≫ underlying Δ[0] N) ≫ e.hom = _
    rw [hk]
    unfold w
    rw [Category.assoc, e.inv_hom_id]
    exact Category.comp_id _
  have ha : a.edge ∈ (equivalenceCore N).obj (Opposite.op ⦋1⦌) := by
    have eq := congrArg SSet.yonedaEquiv he
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at eq
    rw [← eq]
    exact (SSet.yonedaEquiv (k ≫ equivalenceCoreMap e.hom)).property
  obtain ⟨z⟩ := edge_mem_equivalenceCore_iff.mp ha
  let u : a.InvStruct := z.ofEq rfl
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv u.inv))

end

end LeanFormalizations.JointTetrahedronFamiliesTests
