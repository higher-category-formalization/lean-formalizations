module

import LeanFormalizations.Quasicategories.WalkingInversion
import LeanFormalizations.CategoryTheory.InversionPushoutTests

open CategoryTheory EnrichedCategory Limits MonoidalCategory MorphismProperty SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.WalkingInversionTests

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators SimplicialComponents WalkingInversion
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev fold : ArrowShape.{0} ⟶ pointShape := invert ≫ contract
private theorem fold_mark : Mark fold := by
  change IsIso (homMk (C := pointShape.{0}) (x := PUnit.unit) (y := PUnit.unit) PUnit.unit)
  exact (homMk_id (C := pointShape.{0}) PUnit.unit).symm ▸ inferInstanceAs (IsIso (𝟙 _))

-- Marking an equivalence does not make its classifier a cofibration. A putative
-- lift would have to take a *single* object to both distinct interval endpoints.
example : Mark fold ∧ generatingCofibrations.rlp contract.{0} ∧ ¬ HasLiftingProperty fold contract.{0} := by
  refine ⟨fold_mark, generating_rlp_contract, fun hp ↦ ?_⟩
  let sq : CommSq invert fold contract (𝟙 pointShape.{0}) := ⟨(Category.comp_id _).symm⟩
  obtain ⟨l⟩ := (hp.sq_hasLift sq).exists_lift
  have h₀ := congrArg (fun F : ArrowShape.{0} ⟶ IsoShape ↦ F.obj .source) l.fac_left
  have h₁ := congrArg (fun F : ArrowShape.{0} ⟶ IsoShape ↦ F.obj .target) l.fac_left
  have eq : (SimplicialWalkingArrow.source (K := 𝟙_ SSet.{0})) = .target := h₀.symm.trans h₁
  cases eq

-- Postcomposition may create invertibility. Reflection is only used for a
-- generating-injective (trivially fibrational) factor, not for every functor.
example : Mark invert.{0} ∧ ¬ Mark (𝟙 ArrowShape.{0}) := by
  constructor
  · change IsIso (homMk (C := IsoShape.{0}) (x := .source) (y := .target) PUnit.unit)
    let a : IsoShape.{0} := .source
    let b : IsoShape.{0} := .target
    exact ⟨⟨homMk (x := b) (y := a) PUnit.unit,
      (homMk_comp (x := a) (y := b) (z := a) PUnit.unit PUnit.unit).trans (homMk_id a),
      (homMk_comp (x := b) (y := a) (z := b) PUnit.unit PUnit.unit).trans (homMk_id b)⟩⟩
  · intro h
    let a : ArrowShape.{0} := .source
    let b : ArrowShape.{0} := .target
    let e := homMk (x := a) (y := b) PUnit.unit
    let : IsIso e := h
    obtain ⟨v, _⟩ := homMk_surjective b a (inv e)
    exact v.property.elim

end
end LeanFormalizations.Quasicategories.WalkingInversionTests
