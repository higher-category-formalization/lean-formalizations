import LeanFormalizations.Quasicategories.AugmentedSimplicialRestrictionAdjoints

open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory
open scoped Simplicial

universe u
namespace SSet.CisinskiAugmented

noncomputable section

-- Verify all original public statements by ordinary import, with their
-- actual domains, codomains, augmentation arrows, and both adjoints.
example : RawAugmented.{u} ≌ SSet.Augmented.{u} :=
  tripleEquivalence

example :
    tripleEquivalence.{u}.functor ⋙ SimplicialObject.Augmented.drop ≅ restriction.{u} :=
  restrictionIso

example (X : SSet.{u}) :
    (componentAugmentation X).hom.app (op ⦋0⦌) = (↾π₀.mk : X _⦋0⦌ ⟶ π₀ X) :=
  componentAugmentation_zero X

example {X : SSet.{u}} {E : Type u}
    (a : X ⟶ (SimplicialObject.const (Type u)).obj E) :
    (componentAugmentation X).hom ≫ (SimplicialObject.const (Type u)).map (componentDesc a) = a :=
  componentDesc_fac a

example {X : SSet.{u}} {E : Type u}
    (a : X ⟶ (SimplicialObject.const (Type u)).obj E) (v : π₀ X ⟶ E)
    (h : (componentAugmentation X).hom ≫ (SimplicialObject.const (Type u)).map v = a) :
    componentDesc a = v :=
  componentDesc_unique a v h

example : componentAugmentationFunctor.{u} ⊣ SimplicialObject.Augmented.drop :=
  componentAugmentationAdjunction

example : SimplicialObject.Augmented.drop ⊣ terminalAugmentationFunctor.{u} :=
  terminalAugmentationAdjunction

example : leftExtension.{u} ⊣ restriction.{u} :=
  leftExtensionAdjunction

example : restriction.{u} ⊣ rightExtension.{u} :=
  rightExtensionAdjunction

example (X : SSet.{u}) :
    tripleEquivalence.functor.obj (leftExtension.obj X) ≅ componentAugmentation X :=
  leftExtensionTripleIso X

example (X : SSet.{u}) :
    tripleEquivalence.functor.obj (rightExtension.obj X) ≅ terminalAugmentation X :=
  rightExtensionTripleIso X

example (X : SSet.{u}) :
    (leftExtension.obj X).obj (op (WithInitial.star : AugmentedSimplexCategory)) ≅ π₀ X :=
  leftExtensionMinusOneIso X

example (X : SSet.{u}) :
    (rightExtension.obj X).obj (op (WithInitial.star : AugmentedSimplexCategory)) ≅ (PUnit : Type u) :=
  rightExtensionMinusOneIso X

example (X : SSet.{u}) :
    rawZeroAugmentation (leftExtension.obj X) ≅
      Arrow.mk (↾π₀.mk : X _⦋0⦌ ⟶ π₀ X) :=
  leftExtensionAugmentationArrowIso X

example (X : SSet.{u}) :
    rawZeroAugmentation (rightExtension.obj X) ≅
      Arrow.mk (Types.isTerminalPUnit.from (X _⦋0⦌)) :=
  rightExtensionAugmentationArrowIso X

-- Moving controls on the actual components quotient of a disconnected set.
abbrev boolConst : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

example : π₀.mk (X := boolConst) false ≠ π₀.mk (X := boolConst) true := by
  intro h
  have hh := congrArg (fun z : π₀ boolConst => componentDesc (𝟙 boolConst) z) h
  simp only [componentDesc_mk] at hh
  change false = true at hh
  contradiction

example : (terminalAugmentation boolConst).hom.app (op ⦋0⦌) false =
    (terminalAugmentation boolConst).hom.app (op ⦋0⦌) true := rfl

example : (componentAugmentationFunctor.map
    ((SimplicialObject.const (Type 0)).map (↾Bool.not))).right
        (π₀.mk (X := boolConst) false) = π₀.mk (X := boolConst) true :=
  mapπ₀_mk _ _

end
end SSet.CisinskiAugmented
