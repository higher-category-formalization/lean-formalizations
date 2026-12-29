module

import LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory EnrichedCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpaceTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory
noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev pt (j : Fin 2) : (Δ[0] : SSet.{0}) ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm j)
private abbrev H := I ⊗ I
private def labels : SimplicialWalkingArrow I → asSCat H
  | .source => .source
  | .target => .target
private abbrev iso := walkingArrowIso (D := asSCat H) labels
private abbrev sourceLabels (j : Fin 2) := labels ∘ (walkingSimplicialArrow.map (pt j)).obj

-- The two coordinates are independent: the first is the parameter, the second is the
-- original walking hom. Restricting the parameter and restricting the source pin different coordinates.
private def family : I ⟶ space (C := asSCat I) (D := asSCat H) labels := curry (β_ I I).hom ≫ iso.inv

private theorem parameterFace (j : Fin 2) :
    uncurry (pt j ≫ family ≫ iso.hom) = (I ◁ pt j) ≫ (β_ I I).hom := by
  erw [family, Category.assoc (curry (β_ I I).hom), iso.inv_hom_id, Category.comp_id,
    uncurry_natural_left, uncurry_curry]
  rfl

private theorem sourceFace (j : Fin 2) :
    uncurry (family ≫ pre labels (walkingSimplicialArrow.map (pt j)) ≫
      (walkingArrowIso (D := asSCat H) (sourceLabels j)).hom) = (pt j ▷ I) ≫ (β_ I I).hom := by
  erw [walkingArrowIso_pre labels (pt j), family, Category.assoc (curry (β_ I I).hom),
    iso.inv_hom_id_assoc, uncurry_pre_app, uncurry_curry]
  rfl

example : pt 0 ≫ family ≠ pt 1 ≫ family := by
  intro e
  have h := congrArg (fun g ↦ uncurry (g ≫ iso.hom)) e
  simp only [Category.assoc, parameterFace] at h
  let z : (I ⊗ (Δ[0] : SSet.{0})) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun g : I ⊗ (Δ[0] : SSet.{0}) ⟶ H ↦
    stdSimplex.obj₀Equiv (g.app _ z).1) h)

example : uncurry (family ≫ pre labels (walkingSimplicialArrow.map (pt 0)) ≫
      (walkingArrowIso (D := asSCat H) (sourceLabels 0)).hom) ≠
    uncurry (family ≫ pre labels (walkingSimplicialArrow.map (pt 1)) ≫
      (walkingArrowIso (D := asSCat H) (sourceLabels 1)).hom) := by
  intro h
  have e := (sourceFace 0).symm.trans (h.trans (sourceFace 1))
  let z : ((Δ[0] : SSet.{0}) ⊗ I) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun g : (Δ[0] : SSet.{0}) ⊗ I ⟶ H ↦
    stdSimplex.obj₀Equiv (g.app _ z).2) e)

-- A composition test with two genuinely composable nonidentity arrows. Preserving
-- the unit of the discrete additive monoid ℕ alone would allow the assignment n ↦ n².
private abbrev N := (SimplicialObject.const (Type 0)).obj ℕ
private def add : N ⊗ N ⟶ N where
  app _ := TypeCat.ofHom fun p ↦ Nat.add p.1 p.2
  naturality _ _ _ := rfl

private def monoidCat : SCat.{0} :=
  @EnrichedCat.of SSet.{0} _ _ Unit
    { Hom := fun _ _ ↦ N
      id := fun _ ↦ SSet.const (Y := N) (0 : ℕ)
      comp := fun _ _ _ ↦ add
      id_comp := by
        intro _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; exact Nat.zero_add
      comp_id := by
        intro _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; exact Nat.add_zero
      assoc := by
        intro _ _ _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
        rintro ⟨a,b,c⟩; exact Nat.add_assoc a b c }

private abbrev only : monoidCat := ()
private abbrev action (a : (space (C := monoidCat) (D := monoidCat) id) _⦋0⦌) (b : ℕ) : ℕ :=
  (a.hom only only).app (op ⦋0⦌) (𝟙 _) b
example : ¬ ∃ a : (space (C := monoidCat) (D := monoidCat) id) _⦋0⦌,
    ∀ b : ℕ, action a b = b * b := by
  rintro ⟨a, h⟩
  have e := a.comp only only only (op ⦋0⦌) (𝟙 _) (1 : ℕ) (1 : ℕ)
  change action a 2 = action a 1 + action a 1 at e
  rw [h 2, h 1] at e
  exact (by decide : 2 * 2 ≠ 1 * 1 + 1 * 1) e

end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpaceTests
