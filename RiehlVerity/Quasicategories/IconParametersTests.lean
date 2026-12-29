module

import all RiehlVerity.Quasicategories.IconParameters
import all LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
import all LeanFormalizations.Quasicategories.ComponentSubcomplex

/-!
# Global icons with empty, disconnected and simplex parameters

The source is the point and the target is the two-object simplicial
category with terminal homs. No bijection exists for either parameter.
At the discrete pair all four assignments occur, whereas a powered
functor is determined by a single Boolean.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.IconParametersTests

open RightMappingComparison SimplicialCategoryGenerators DiscreteTargetLabels IconParameters

private abbrev C := pointShape.{0}
private abbrev D := unitHoms Bool
private abbrev Z := disc Empty
private abbrev B := disc Bool

private theorem empty_no_equiv :
    ¬ Nonempty (Maps C D Z ≃ (Z ⟶ icon C D)) := by
  rintro ⟨e⟩
  let f := choosePoint false Z
  let g := choosePoint true Z
  have he : e f.val = e g.val := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro x
    exact Empty.elim x
  have h := congrArg (fun k : Maps C D Z ↦ k.obj) (e.injective he)
  exact Bool.false_ne_true (congrFun (f.property.symm.trans (h.trans g.property)) PUnit.unit)

private theorem disconnected_misses :
    varying (𝟙 B) ∉ Set.range (IconParameters.compare (C := C) (D := D) (X := B)) := by
  rintro ⟨F, h⟩
  have a := varying_label (T := Bool) (𝟙 B) (op ⦋0⦌) false
  have b := varying_label (T := Bool) (𝟙 B) (op ⦋0⦌) true
  rw [← h] at a b
  exact Bool.false_ne_true (a.symm.trans b)

-- Any prescribed pair of endpoint labels can be read from a map into
-- the icon space, whether or not it comes from one functor.
private theorem both_labels (f : Bool → Bool) :
    ∃ g : B ⟶ icon C D, ∀ x : Bool, (g.app (op ⦋0⦌) x).obj PUnit.unit = f x := by
  let a := (SimplicialObject.const (Type 0)).map (TypeCat.ofHom f)
  exact ⟨varying a, fun x ↦ varying_label a _ x⟩

private theorem obj_injective :
    Function.Injective (fun F : Maps C D B ↦ (show Bool from F.obj PUnit.unit)) := by
  intro F G h
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) (fun x y ↦ ?_)
  · cases x
    exact h
  · apply MonoidalClosed.uncurry_injective
    exact CartesianMonoidalCategory.toUnit_unique _ _

private theorem disconnected_no_equiv :
    ¬ Nonempty (Maps C D B ≃ (B ⟶ icon C D)) := by
  rintro ⟨e⟩
  choose g hg using both_labels
  have hi : Function.Injective g := by
    intro f k h
    funext x
    rw [← hg f x, h, hg k x]
  have le := Fintype.card_le_of_injective _ (obj_injective.comp (e.symm.injective.comp hi))
  simp at le

private theorem simplex_case {A T : SCat.{0}} (n : ℕ) :
    Function.Bijective (IconParameters.compare (C := A) (D := T) (X := Δ[n])) := by
  have : (Δ[n] : SSet.{0}).IsConnected := by
    apply (SSet.isConnected_iff_nonempty_unique _).mpr
    refine ⟨⟨⟨π₀.mk (stdSimplex.obj₀Equiv.symm 0)⟩, fun c ↦ ?_⟩⟩
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    exact stdSimplex_vertex_component_eq v _
  exact IconParameters.bijective

end LeanFormalizations.Quasicategories.IconParametersTests
