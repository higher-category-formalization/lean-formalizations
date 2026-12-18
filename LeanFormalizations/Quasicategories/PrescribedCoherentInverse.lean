module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# Completing a prescribed coherent inverse

The proof of
[HTT Proposition 3.1.3.5, printed p. 156](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=174)
uses that the constructed homotopy inverse is a categorical equivalence
on each fiber. For a categorical equivalence of quasicategories, the
precomposition test at the target recovers the second coherent homotopy
for the same specified inverse.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (lift)

universe u

namespace LeanFormalizations.Quasicategories

/-- A given coherent left inverse of a categorical equivalence of
quasicategories is a categorical equivalence and has the other coherent
cylinder with the prescribed endpoints. -/
theorem categoricalEquivalences_and_coherentRightInverse_of_coherentLeftInverse
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) (r : B ⟶ A)
    (H : A ⊗ coherentIso.{u} ⟶ A)
    (h₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = f ≫ r)
    (h₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = 𝟙 A) :
    categoricalEquivalences r ∧ ∃ K : B ⊗ coherentIso.{u} ⟶ B,
      lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ K = r ≫ f ∧
      lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ K = 𝟙 B := by
  have hA := functionSpaceIsoClass_eq_of_coherentCylinder H h₀ h₁
  have hB : functionSpaceIsoClass (r ≫ f) = functionSpaceIsoClass (𝟙 B) := by
    apply (hf B).injective
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, Category.comp_id, ← Category.assoc,
      ← post_functionSpaceIsoClass, hA, post_functionSpaceIsoClass, Category.id_comp]
  exact ⟨(categoricalEquivalences_iff_exists_inverse r).2 ⟨f, hB, hA⟩,
    exists_coherentCylinder_of_functionSpaceIsoClass_eq hB⟩

end LeanFormalizations.Quasicategories
