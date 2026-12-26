module

import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.CategoryTheory.SingleObj

/-!
# Prescribing units and counits

Check the three separate criteria with the native coherent nerve and the
actual endpoint transports, including when the two labels coincide.

The one-object category of the group of order two illustrates the obstruction
in [DTT Phase II 3a I §4][dtt]. In the strict 2-category of categories the
identity functor is adjoint to itself with either the trivial pair of cells
or the pair given by the nonidentity group element. Mixing the two fails the
first triangle. This calculation tests compatibility at the level of 2-cells.

Mathlib APIs used under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Adjunctions][adj] and [image cells][image] by Yuma Mizuno and Fernando Chu,
  copyright (c) 2023 Yuma Mizuno.
* [One-object categories][one] and [2-cells of Cat][cells] by Yury Kudryashov,
  copyright (c) 2019 Yury Kudryashov.

[dtt]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L87-L112
[image]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L387-L402
[one]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/SingleObj.lean#L50-L75
[cells]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L118-L165
-/

open CategoryTheory Bicategory SimplicialCategory
open scoped Simplicial

namespace LeanFormalizations.PrescribedAdjunctionEligibilityTests

open InfinityCosmos InfinityCosmos.HomotopyTwoCategory CompleteSegalSpaces

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev N := coherentNerveCosmologicalFunctor.{0}.homotopyTwoFunctor
private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

variable {X Y : SSet.QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

private abbrev unitImage (η : 𝟙 (of X) ⟶ f ≫ g) : 𝟙 (N.obj (of X)) ⟶ N.map f ≫ N.map g :=
  eqToHom (N.map_id (of X)).symm ≫ N.map₂ η ≫ eqToHom (N.map_comp f g)

private abbrev counitImage (ε : g ≫ f ⟶ 𝟙 (of Y)) : N.map g ≫ N.map f ⟶ 𝟙 (N.obj (of Y)) :=
  eqToHom (N.map_comp g f).symm ≫ N.map₂ ε ≫ eqToHom (N.map_id (of Y))

private theorem localEquivalence (U V : SSet.QCat.{0}) :
    SSet.categoricalEquivalences (E.map U V) :=
  coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V

local instance sourceQuasicategory (U V : SSet.QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance targetQuasicategory (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

/-- The three tests use the actual comparison cells of the coherent nerve, including
the changes of endpoints for identities and composites. -/
theorem nerveEligibility (η : 𝟙 (of X) ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 (of Y)) :
    ((∃ a : Bicategory.Adjunction f g, a.unit = η) ↔
      ∃ a : Bicategory.Adjunction (N.map f) (N.map g), a.unit = unitImage f g η) ∧
    ((∃ a : Bicategory.Adjunction f g, a.counit = ε) ↔
      ∃ a : Bicategory.Adjunction (N.map f) (N.map g), a.counit = counitImage f g ε) ∧
    ((∃ a : Bicategory.Adjunction f g, a.unit = η ∧ a.counit = ε) ↔
      ∃ a : Bicategory.Adjunction (N.map f) (N.map g),
        a.unit = unitImage f g η ∧ a.counit = counitImage f g ε) := by
  have xx := localEquivalence X X
  have xy := localEquivalence X Y
  have yx := localEquivalence Y X
  have yy := localEquivalence Y Y
  exact ⟨exists_adjunction_with_unit_iff (f := f) (g := g) E xx xy yx yy η,
    exists_adjunction_with_counit_iff (f := f) (g := g) E xx xy yx yy ε,
    exists_adjunction_with_unit_counit_iff (f := f) (g := g) E xx xy yx yy η ε⟩

/-- A target adjunction supplies both source cells, with their exact prescribed images. -/
theorem nerveRecovery (a : Bicategory.Adjunction (N.map f) (N.map g)) :
    ∃ b : Bicategory.Adjunction f g, N.mapAdjunction b = a ∧
      unitImage f g b.unit = a.unit ∧ counitImage f g b.counit = a.counit := by
  let b := liftEnrichedAdjunction (f := f) (g := g) E
    (localEquivalence X X) (localEquivalence X Y) (localEquivalence Y X) (localEquivalence Y Y) a
  have h : N.mapAdjunction b = a := mapAdjunction_liftEnrichedAdjunction (f := f) (g := g) E
    (localEquivalence X X) (localEquivalence X Y) (localEquivalence Y X) (localEquivalence Y Y) a
  refine ⟨b, h, ?_, ?_⟩
  · exact (N.mapAdjunction_unit' b).symm.trans (congrArg Bicategory.Adjunction.unit h)
  · exact (N.mapAdjunction_counit' b).symm.trans (congrArg Bicategory.Adjunction.counit h)

/-- The two labels may coincide. Exercise the joint prescription with the
identity adjunction. -/
theorem sameLabel (X : SSet.QCat.{0}) :
    let a := Bicategory.Adjunction.id (of X)
    ∃ b : Bicategory.Adjunction (N.map (𝟙 (of X))) (N.map (𝟙 (of X))),
      b.unit = unitImage _ _ a.unit ∧ b.counit = counitImage _ _ a.counit := by
  intro a
  exact (nerveEligibility (𝟙 _) (𝟙 _) a.unit a.counit).2.2.mp ⟨a, rfl, rfl⟩

section Joint

open Quasicategories

private abbrev nerveArrow {A B : SSet.QCat.{0}} (u : of A ⟶ of B) :
    of (E.obj A) ⟶ of (E.obj B) := N.map u

open MonoidalCategory AdjunctionTriangles in
/-- The two fixed-boundary spaces compare under the coherent nerve on arbitrary
unit and counit candidates, before any assumption of eligibility. -/
theorem nerveTriangleSpaces
    (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y)))) :
    HasSimplicialHomotopyInverse (leftMap f g η ε E ⊗ₘ rightMap f g η ε E) :=
  hasSimplicialHomotopyInverse_pairMap f g η ε E (localEquivalence X Y) (localEquivalence Y X)

open MonoidalCategory in
/-- The coherent nerve detects simultaneous fillability for the two actual
image representatives, including the changes of endpoints. -/
theorem nerveTriangleFillers
    (z : ((eligibleUnitRepresentatives f g : SSet) ⊗
      (eligibleCounitRepresentatives f g : SSet)) _⦋0⦌) :
    HasAdjunctionTriangles f g z ↔
      HasAdjunctionTriangles (nerveArrow f) (nerveArrow g)
        (((eligibleUnitRepresentativesMap E f g (localEquivalence X X) (localEquivalence X Y)
          (localEquivalence Y X) (localEquivalence Y Y)) ⊗ₘ
          (eligibleCounitRepresentativesMap E f g (localEquivalence X X) (localEquivalence X Y)
          (localEquivalence Y X) (localEquivalence Y Y))).app _ z) :=
  hasAdjunctionTriangles_map_iff f g E (localEquivalence X X) (localEquivalence X Y)
    (localEquivalence Y X) (localEquivalence Y Y) z

private abbrev jointMap :
    (jointAdjunctionRepresentatives f g : SSet) ⟶
      (jointAdjunctionRepresentatives (nerveArrow f) (nerveArrow g) : SSet) :=
  jointAdjunctionRepresentativesMap f g E (localEquivalence X X) (localEquivalence X Y)
    (localEquivalence Y X) (localEquivalence Y Y)

/-- The coherent nerve compares the joint locus for any fixed arrows. -/
theorem nerveJointComparison : HasSimplicialHomotopyInverse (jointMap f g) :=
  hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap f g E
    (localEquivalence X X) (localEquivalence X Y) (localEquivalence Y X) (localEquivalence Y Y)

/-- The comparison carries the entire represented adjunction to its image. -/
theorem nerveJointComponents (c : SSet.π₀ (jointAdjunctionRepresentatives f g : SSet)) :
    jointAdjunctionComponentsEquiv (nerveArrow f) (nerveArrow g)
      (SSet.mapπ₀ (jointMap f g) c) =
        N.mapAdjunction (jointAdjunctionComponentsEquiv f g c) :=
  jointAdjunctionRepresentativesMap_components f g E
    (localEquivalence X X) (localEquivalence X Y) (localEquivalence Y X) (localEquivalence Y Y) c

/-- An actual pair of vertices maps to the component of the transported identity
adjunction, including both endpoint transports. -/
theorem nerveJointIdentity (A : SSet.QCat.{0}) :
    let i := 𝟙 (of A)
    ∃ z : (jointAdjunctionRepresentatives i i : SSet) _⦋0⦌,
      jointAdjunctionComponentsEquiv (nerveArrow i) (nerveArrow i)
        (SSet.π₀.mk ((jointMap i i).app _ z)) = N.mapAdjunction (Bicategory.Adjunction.id (of A)) := by
  intro i
  let e := jointAdjunctionComponentsEquiv i i
  obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective (e.symm (Bicategory.Adjunction.id (of A)))
  refine ⟨z, ?_⟩
  rw [← SSet.mapπ₀_mk, nerveJointComponents, hz]
  exact congrArg N.mapAdjunction (e.apply_symm_apply _)

end Joint

end

section TwoElements

local instance : CommGroup Bool where
  inv := id
  inv_mul_cancel := by decide
  mul_comm := by decide
  one := false
  mul := Bool.xor
  one_mul := by decide
  mul_one := by decide
  mul_assoc := by decide

private abbrev C := Cat.of (SingleObj Bool)

private theorem xor_swap (b : Bool) : Bool.xor true b = Bool.xor b true := by
  cases b <;> rfl

private def twisted : Bicategory.Adjunction (𝟙 C) (𝟙 C) where
  unit := ⟨{ app := fun _ => true
             naturality := by
               intro X Y f
               change Bool.xor true f = Bool.xor f true
               exact xor_swap f }⟩
  counit := ⟨{ app := fun _ => true
               naturality := by
                 intro X Y f
                 change Bool.xor true f = Bool.xor f true
                 exact xor_swap f }⟩
  left_triangle := by
    apply Cat.Hom₂.ext
    ext X
    rfl
  right_triangle := by
    apply Cat.Hom₂.ext
    ext X
    rfl

theorem separateButIncompatible :
    let η := (Bicategory.Adjunction.id C).unit
    let ε := twisted.counit
    (∃ a : Bicategory.Adjunction (𝟙 C) (𝟙 C), a.unit = η) ∧
    (∃ a : Bicategory.Adjunction (𝟙 C) (𝟙 C), a.counit = ε) ∧
    ¬ ∃ a : Bicategory.Adjunction (𝟙 C) (𝟙 C), a.unit = η ∧ a.counit = ε := by
  refine ⟨⟨Bicategory.Adjunction.id C, rfl⟩, ⟨twisted, rfl⟩, ?_⟩
  rintro ⟨a, hu, hc⟩
  have h := a.left_triangle
  rw [hu, hc] at h
  have e := congrArg (fun z => z.toNatTrans.app (SingleObj.star Bool)) h
  exact Bool.noConfusion (show true = false from e)

/-- Ordinary Cat control for the mixing condition on the right of
`jointAdjunctionRepresentatives_eq_top_iff`. The two individually valid
choices give an incompatible pair of cells. -/
theorem mixingFails :
    ¬ ∀ a b : Bicategory.Adjunction (𝟙 C) (𝟙 C),
      ∃ d : Bicategory.Adjunction (𝟙 C) (𝟙 C), d.unit = a.unit ∧ d.counit = b.counit := by
  intro h
  exact separateButIncompatible.2.2 (h (Bicategory.Adjunction.id C) twisted)

end TwoElements
end LeanFormalizations.PrescribedAdjunctionEligibilityTests
