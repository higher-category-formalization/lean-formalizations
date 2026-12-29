module

public import RiehlVerity.InfinityCosmos.CospanCollapses
public import RiehlVerity.InfinityCosmos.NerveRestriction
public import RiehlVerity.InfinityCosmos.AdjunctionUnderLifting
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryRepresentables

/-!
# Pullbacks along an identity

[Elements, Exercise 2.3.iv](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=71),
printed p. 57. Keep one leg of a wide cospan and send the others to
identities. Apply the cotensor action to the adjunctions under the point
of B.5.i and the lifting of B.5.1. The point power is only isomorphic to
the original object, so paste once more to lift through the actual diagonal.

The proof uses Mathlib's [constant simplicial maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean#L49-L62)
by Johan Commelin, Kim Morrison and Adam Topaz (copyright (c) 2021 Kim Morrison)
and [maps to the monoidal unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L65-L82)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier (copyright (c) 2019
Kim Morrison, Adam Topaz). All rights reserved. Mathlib is licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory SimplicialCategory
open scoped MonoidalCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.IdentityPullbacks

open HomotopyTwoCategory AbsoluteLifting CospanCollapses DiagramLimits NerveRestriction
open SimplicialCotensor

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D) (A : D)

private theorem pointIso : IsIso (K.cotensor (nerve PUnit.{v+1}) A).diagonal := by
  let U := unit A
  let T := K.cotensor (nerve PUnit.{v+1}) A
  let i : 𝟙_ SSet.{v} ⟶ nerve PUnit.{v+1} := SSet.const (nerveEquiv.symm PUnit.unit)
  let p := CartesianMonoidalCategory.toUnit (nerve PUnit.{v+1})
  have h : p ≫ i = 𝟙 _ := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    ext X
  change IsIso (U.restrict T p)
  refine ⟨T.restrict U i, ?_, ?_⟩
  · rw [← restrict_comp, CartesianMonoidalCategory.toUnit_unique (i ≫ p) (𝟙 _), restrict_id]
  · rw [← restrict_comp, h, restrict_id]

attribute [local instance] NerveRestriction.strictOp

/-- Every ∞-category admits pullbacks with an identity leg. The parameter is
the entire arrow object, with no choice of a limit operation on general cospans. -/
theorem hasLimit {J : Type v} (j : J) :
    DiagramLimits.HasLimit K (nerve (WidePullbackShape J)) A
      (restriction K A (nerveMap (collapse j))) := by
  let F := catAction K A
  let k := (point (WidePullbackShape J)).toCatHom.op
  let r := zero.{v}.toCatHom.op
  let u := (collapse j).toCatHom.op
  have lift : ∃ ρ : F.map r ≫ F.map k ⟶ F.map u,
      Nonempty (RightLift.IsAbsKan (RightLift.mk (F.map r) ρ)) :=
    ⟨_, AdjunctionUnderLifting.map_right F (collapseAdjunction j) pointAdjunction
      (triangles j).1 (triangles j).2 (counit_under j)⟩
  have : IsIso (K.cotensor (nerve PUnit.{v+1}) A).diagonal := pointIso K A
  let E := equivalenceOfRepresentableEquivalence K
    (IsRepresentableEquivalence.of_isIso (K.cotensor (nerve PUnit.{v+1}) A).diagonal)
  have w : constant K (nerve (WidePullbackShape J)) A =
      constant K (nerve PUnit.{v+1}) A ≫ F.map k := by
    rw [constant_restriction K A (nerveMap (point (WidePullbackShape J))),
      ← catAction_map]
    rfl
  unfold DiagramLimits.HasLimit DiagramLimits.IsLimit
  rw [w, ← catAction_map]
  obtain ⟨ρ, ⟨H⟩⟩ := lift
  exact ⟨_, _, (isAbsKan_iff_pasteRight H _).mp ⟨rightOfAdjunction E.adj (F.map r)⟩⟩

end LeanFormalizations.InfinityCosmos.IdentityPullbacks
