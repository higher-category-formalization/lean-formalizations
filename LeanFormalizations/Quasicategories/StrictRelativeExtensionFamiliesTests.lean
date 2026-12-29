module

import LeanFormalizations.Quasicategories.StrictRelativeExtensionFamilies

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.StrictRelativeExtensionFamiliesTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory
noncomputable section

private abbrev O : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev A : SCat.{0} := asSCat (⊥_ SSet.{0})
private abbrev B : SCat.{0} := asSCat O
private abbrev C : SCat.{0} := asSCat I
private abbrev j : EnrichedFunctor SSet.{0} A B := walkingSimplicialArrow.map (initial.to O)
private abbrev p : EnrichedFunctor SSet.{0} C B := walkingSimplicialArrow.map (stdSimplex.isTerminalObj₀.from I)
private def φ : B → C
  | .source => .source
  | .target => .target

-- The old category has no forward arrows, and the prescribed target sends the
-- new arrow to the unique arrow. Thus the strict extensions can vary in Δ¹.
private def boundary : RelativeBoundary j p φ where
  old := walkingSimplicialArrow.map (initial.to I)
  lower := EnrichedFunctor.id SSet B
  old_obj := by funext x; cases x <;> rfl
  lower_obj := by funext x; cases x <;> rfl

private abbrev e := walkingArrowIso (D := C) φ
private def m : I ⟶ space φ := curry (snd O I) ≫ e.inv

private theorem m_old : m ≫ pre φ j = constantMap I boundary.old boundary.old_obj := by
  apply (cancel_mono (walkingArrowIso (S := ⊥_ SSet.{0}) (φ ∘ j.obj)).hom).1
  apply uncurry_injective
  exact (IsInitial.isInitialObj (tensorRight I) _ initialIsInitial).hom_ext _ _

private theorem m_lower : m ≫ post φ p = constantMap I boundary.lower boundary.lower_obj := by
  apply (cancel_mono (walkingArrowIso (S := O) (p.obj ∘ φ)).hom).1
  exact (IsTerminal.isTerminalObj (ihom O) _ stdSimplex.isTerminalObj₀).hom_ext _ _

private def varying : I ⟶ strictExtensionSpace boundary := by
  refine pullback.lift m (toUnit I) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, restrictionPair, boundaryPoint, lift_fst]
    exact m_old.trans (constantMap_natural (toUnit I) boundary.old boundary.old_obj).symm
  · simp only [Category.assoc, restrictionPair, boundaryPoint, lift_snd]
    exact m_lower.trans (constantMap_natural (toUnit I) boundary.lower boundary.lower_obj).symm

private theorem varying_forget : varying ≫ strictExtensionForget boundary = m := pullback.lift_fst ..

private abbrev pt (v : Fin 2) : O ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm v)

-- The two endpoints really are different strict extension families, even though
-- their original restrictions and target functors are identical.
set_option backward.isDefEq.respectTransparency false in
example : pt 0 ≫ varying ≠ pt 1 ≫ varying := by
  intro h
  have hh := congrArg (fun g : O ⟶ strictExtensionSpace boundary ↦
    g ≫ strictExtensionForget boundary ≫ e.hom) h
  have hv : varying ≫ strictExtensionForget boundary ≫ e.hom = curry (snd O I) := by
    rw [← Category.assoc, varying_forget]
    change (curry (snd O I) ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (pt 0 ≫ varying) ≫ strictExtensionForget boundary ≫ e.hom =
    (pt 1 ≫ varying) ≫ strictExtensionForget boundary ≫ e.hom at hh
  simp only [Category.assoc, hv] at hh
  have he : O ◁ pt 0 ≫ snd O I = O ◁ pt 1 ≫ snd O I := by
    simpa only [uncurry_natural_left, uncurry_curry] using congrArg uncurry hh
  rw [whiskerLeft_snd, whiskerLeft_snd] at he
  let z : (O ⊗ O) _⦋0⦌ := (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  have he' := ConcreteCategory.congr_hom (congr_app he (op ⦋0⦌)) z
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg stdSimplex.obj₀Equiv he')

-- The nonconstant actual powered-target family satisfies both original triangles.
example : let F := strictExtensionEquiv boundary I varying
    j.comp SSet F.val.val = boundary.old.comp SSet (constantPower I C) ∧
      F.val.val.comp SSet (powerMap I p) = boundary.lower.comp SSet (constantPower I B) :=
  (strictExtensionEquiv boundary I varying).property

-- Parameter restriction acts by the actual power map, including at either endpoint.
example (v : Fin 2) :
    (strictExtensionEquiv boundary O (pt v ≫ varying)).val.val =
      (strictExtensionEquiv boundary I varying).val.val.comp SSet (restrictPower (pt v) C) :=
  strictExtensionEquiv_natural boundary (pt v) varying

-- Even the empty parameter has the actual strict relative family given by
-- the empty map into the pullback.
example : Nonempty (StrictFamily boundary (⊥_ SSet.{0})) :=
  ⟨strictExtensionEquiv boundary _ (initial.to _)⟩

end
end LeanFormalizations.Quasicategories.StrictRelativeExtensionFamiliesTests
