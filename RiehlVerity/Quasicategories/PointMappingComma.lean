module

import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import LeanFormalizations.Quasicategories.MappingSpacesKan
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import RiehlVerity.Quasicategories.CommaHomotopyComparison

/-!
# Left and right mapping spaces and the comma of two points

[Riehl–Verity, *Elements*, Exercise D.6.i, p.530](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=544)
uses the two slice fibers of HTT §1.2.2. In the quasicategory model,
Definition 3.4.9 takes the comma pullback of the two points. Its base is
a product of points. Identify that product with one point while preserving
the arrow, then transport both existing simplicial homotopy equivalences
to this common target. The Kan proofs for the slice fibers are independent
of this identification.

Mathlib [cartesian pairing](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L232-L267)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright 2019 Kim Morrison and Adam Topaz),
[transport of pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L80-L102)
and [pullback isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L186-L217)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial
universe u

namespace LeanFormalizations.Quasicategories.PointMapping
open CommaHomotopyComparison
variable {X : SSet.{u}} (x y : X _⦋0⦌)
local notation "a" => (SSet.const x : Δ[0] ⟶ X)
local notation "b" => (SSet.const y : Δ[0] ⟶ X)

local notation "p" => (SSet.const (Y := X ⊗ X) (x, y) : Δ[0] ⟶ X ⊗ X)
local notation "i" => pullback.fst (arrowEndpoints X) p
local notation "j" => pullback.snd (a ⊗ₘ b) (arrowEndpoints X)

/-- Replacing the product of points by one point preserves the underlying arrow. -/
theorem presentation :
    ∃ e : cylinderMappingFiber x y ≅ comma a b, e.hom ≫ j = i := by
  let P : SSet.{u} := Δ[0]
  let d : P ≅ P ⊗ P :=
    ⟨lift (𝟙 P) (𝟙 P), fst P P, CartesianMonoidalCategory.lift_fst _ _,
      by
        apply CartesianMonoidalCategory.hom_ext <;>
          exact stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have h : p = d.hom ≫ (a ⊗ₘ b) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro z
    rfl
  have s : IsPullback (pullback.snd (arrowEndpoints X) p ≫ d.hom) i
      (a ⊗ₘ b) (arrowEndpoints X) :=
    (IsPullback.of_hasPullback (arrowEndpoints X) p).flip.of_iso
      (Iso.refl _) d (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simpa using h) (by simp)
  exact ⟨s.isoPullback, s.isoPullback_hom_snd⟩

/-- Both slice fibers compare with one and the same point comma object. -/
theorem comparison [X.Quasicategory] :
    (rightMappingSpace x y).KanComplex ∧ (leftMappingSpace x y).KanComplex ∧
    (comma a b).KanComplex ∧
      ∃ (r : rightMappingSpace x y ⟶ comma a b) (l : leftMappingSpace x y ⟶ comma a b),
        HasSimplicialHomotopyInverse r ∧ HasSimplicialHomotopyInverse l ∧
        r ≫ j = rightMappingSpaceToCylinderFiber x y ≫ i ∧
        l ≫ j = leftMappingSpaceToCylinderFiber x y ≫ i := by
  obtain ⟨e, he⟩ := presentation x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (comma a b).KanComplex := kanComplex_of_iso e.inv
  refine ⟨inferInstance, inferInstance, inferInstance, rightMappingSpaceToCylinderFiber x y ≫ e.hom,
    leftMappingSpaceToCylinderFiber x y ≫ e.hom, ?_, ?_, ?_, ?_⟩
  · exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) e.hom (Category.id_comp _).symm
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  · exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) e.hom (Category.id_comp _).symm
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)
  · rw [Category.assoc, he]
  · rw [Category.assoc, he]

end LeanFormalizations.Quasicategories.PointMapping
