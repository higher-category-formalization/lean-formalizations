module

public import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Split fiber homotopy equivalences of quasicategories

Emily Riehl and Dominic Verity, *Elements of ∞-Category Theory*,
[1.1.28](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=25) and [D.5.6](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=536).
The relative cylinder starts at the identity. Its transpose gives the first
witness of 1.1.23, while the strict section supplies a constant second witness.

Mathlib's [boundary criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CategoryWithFibrations.lean#L129-L134)
is by Joël Riou (copyright 2025 Joël Riou).
The [coherent interval](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L146-L156)
is by Johns Hopkins Category Theory Seminar and Arnoud van der Leer
(copyright 2026 Johns Hopkins Category Theory Seminar).
[Currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L180)
is by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright 2020 Kim Morrison).
[Cartesian projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L238)
are by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright 2019 Kim Morrison, Adam Topaz). Apache-2.0 is reproduced in
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory MorphismProperty MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst lift_fst)
open scoped Simplicial

universe u

namespace SSet

variable {A B : SSet.{u}} {f : A ⟶ B}

/-- Every specified section of a trivial fibration has the relative cylinder of 1.1.28. -/
theorem exists_splitCylinder_of_section (hf : (monomorphisms SSet).rlp f)
    (s : B ⟶ A) (hs : s ≫ f = 𝟙 B) :
    ∃ H : A ⊗ coherentIso ⟶ A,
      lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = 𝟙 A ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = f ≫ s ∧
      H ≫ f = fst A coherentIso ≫ f :=
  exists_coherentHomotopy_over_of_rlp_monomorphisms hf (Category.id_comp f)
    (by rw [Category.assoc, hs, Category.comp_id])

/-- The given section is the inverse in Definition 1.1.23. Neither fibrancy nor
the equation over the base is needed just to extract this inverse. -/
theorem coherentInverse_of_splitCylinder {s : B ⟶ A} (hs : s ≫ f = 𝟙 B)
    (H : A ⊗ coherentIso ⟶ A)
    (h₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = 𝟙 A)
    (h₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = f ≫ s) :
    ∃ (α : A ⟶ (ihom coherentIso).obj A) (β : B ⟶ (ihom coherentIso).obj B),
      α ≫ coherentIsoEvaluation A coherentIso.x₀ = 𝟙 A ∧
      α ≫ coherentIsoEvaluation A coherentIso.x₁ = f ≫ s ∧
      β ≫ coherentIsoEvaluation B coherentIso.x₀ = s ≫ f ∧
      β ≫ coherentIsoEvaluation B coherentIso.x₁ = 𝟙 B := by
  refine ⟨curry ((β_ A coherentIso).inv ≫ H), curry ((β_ B coherentIso).inv ≫ fst B _),
    ?_, ?_, ?_, ?_⟩
  all_goals rw [comp_coherentIsoEvaluation, uncurry_curry, Iso.hom_inv_id_assoc]
  · exact h₀
  · exact h₁
  · rw [lift_fst, hs]
  · rw [lift_fst]

/-- 1.1.28 and D.5.6. Boundary lifting in all dimensions, the isofibration and
equivalence criterion, and a splitting by a coherent homotopy over the base. -/
theorem trivialFibration_iff_splitCylinder [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    ((∀ n : ℕ, HasLiftingProperty (boundary.{u} n).ι f) ↔
      quasicategoryIsofibrations f ∧ HasCoherentHomotopyInverse f) ∧
    ((quasicategoryIsofibrations f ∧ HasCoherentHomotopyInverse f) ↔
      quasicategoryIsofibrations f ∧ ∃ (s : B ⟶ A) (H : A ⊗ coherentIso ⟶ A),
        s ≫ f = 𝟙 B ∧
        lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = 𝟙 A ∧
        lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = f ≫ s ∧
        H ≫ f = fst A coherentIso ≫ f) := by
  have eq : (monomorphisms SSet).rlp f ↔
      quasicategoryIsofibrations f ∧ HasCoherentHomotopyInverse f := by
    rw [← categoricalFibrations_inf_categoricalEquivalences, inf_iff,
      categoricalFibrations_iff_quasicategoryIsofibrations,
      categoricalEquivalences_iff_hasCoherentHomotopyInverse]
  refine ⟨Iff.trans ?_ eq, ?_, ?_⟩
  · rw [rlp_monomorphisms]
    exact ⟨fun h _ _ _ hi ↦ by obtain ⟨n⟩ := hi; exact h n,
      fun h n ↦ h _ (modelCategoryQuillen.boundary_ι_mem_I n)⟩
  · intro h
    have hf := eq.mpr h
    obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms hf
    obtain ⟨H, hH⟩ := exists_splitCylinder_of_section hf s hs
    exact ⟨h.1, s, H, hs, hH⟩
  · rintro ⟨hi, s, H, hs, h₀, h₁, _⟩
    exact ⟨hi, s, coherentInverse_of_splitCylinder hs H h₀ h₁⟩

end SSet
