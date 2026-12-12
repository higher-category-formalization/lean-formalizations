module

public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Coproducts in the Kan homotopy comparison

The maps inverted by Kan replacement are closed under small coproducts.
This treats all cells of a given degree at once in the skeletal version of
the [simplex attachment argument in HTT,
Proposition 2.2.2.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L303-L322).
The comparison with geometric realization is a separate question.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The coproduct of any small family of maps inverted by Kan replacement
is inverted by Kan replacement. The indexing type may be empty. -/
theorem isIso_toKanHomotopyCategory_map_sigmaMap {I : Type u} {A B : I → SSet.{u}}
    (f : ∀ i, A i ⟶ B i) (hf : ∀ i, IsIso (toKanHomotopyCategory.map (f i))) :
    IsIso (toKanHomotopyCategory.map (Limits.Sigma.map f)) := by
  -- Coproducts of the replacement units are anodyne. The middle map
  -- between the coproducts of replacements is a categorical equivalence.
  have unit (X : I → SSet.{u}) : IsIso (toKanHomotopyCategory.map
      (Limits.Sigma.map fun i ↦ kanReplacementUnit.app (X i))) :=
    isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (MorphismProperty.colimMap _ (fun ⟨i⟩ ↦ anodyneExtensions_kanReplacementUnit (X i)))
  have hrep : IsIso (toKanHomotopyCategory.map
      (Limits.Sigma.map fun i ↦ kanReplacement.map (f i))) :=
    isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalences_sigmaMap _ fun i ↦
        (isIso_toKanHomotopyCategory_map_iff_categoricalEquivalences_kanReplacement_map _).mp (hf i))
  have w : Limits.Sigma.map f ≫ Limits.Sigma.map (fun i ↦ kanReplacementUnit.app (B i)) =
      Limits.Sigma.map (fun i ↦ kanReplacementUnit.app (A i)) ≫
        Limits.Sigma.map (fun i ↦ kanReplacement.map (f i)) := by
    apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_map_assoc, Sigma.ι_map]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ Sigma.ι (fun j ↦ kanReplacement.obj (B j)) i)
      (kanReplacementUnit.naturality (f i))
  rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map
    (Limits.Sigma.map fun i ↦ kanReplacementUnit.app (B i))), ← Functor.map_comp, w,
    Functor.map_comp, isIso_comp_left_iff]
  exact hrep

/-- The same result for the actual commuting comparison of any two
colimit cocones over discrete diagrams, including coproducts preserved
by a pair of functors. -/
theorem isIso_toKanHomotopyCategory_map_of_isColimit_discrete
    {I : Type u} {A B : Discrete I ⥤ SSet.{u}} {c : Cocone A} {d : Cocone B}
    (hc : IsColimit c) (hd : IsColimit d) (f : A ⟶ B) (g : c.pt ⟶ d.pt)
    (w : ∀ i, c.ι.app i ≫ g = f.app i ≫ d.ι.app i)
    (hf : ∀ i, IsIso (toKanHomotopyCategory.map (f.app i))) :
    IsIso (toKanHomotopyCategory.map g) := by
  let W := (isomorphisms _).inverseImage toKanHomotopyCategory.{u}
  let : W.IsStableUnderCoproductsOfShape I :=
    IsStableUnderCoproductsOfShape.mk W I (by
      intro _ _ _ _ p hp
      exact isIso_toKanHomotopyCategory_map_sigmaMap p hp)
  exact IsStableUnderColimitsOfShape.condition (W := W) _ _ _ _ hc hd f hf g w

end LeanFormalizations.Quasicategories
