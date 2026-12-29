module

public import RiehlVerity.InfinityCosmos.RightCommaClassification
public import RiehlVerity.InfinityCosmos.LeftCommaClassification
public import RiehlVerity.InfinityCosmos.FamilyConeCategories
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction

/-!
# Representing cones over families

[Elements Proposition 4.3.1, p. 109](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=123).
For a family with parameter C in A, the equivalence is over C × A
for cones and A × C for cocones. Keep the representing functor fixed
before quantifying over it. The colimit statements are in
[LeftCommaClassification](https://github.com/higher-category-formalization/lean-formalizations/pull/1191).
The last two results restrict representations along every map of parameters
by restricting the corresponding absolute lifting cells.
-/

public section

open CategoryTheory Bicategory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {C X : D}
    (K : InfinityCosmos D)

namespace DiagramLimits

variable (J : SSet.{v}) (A : D) (d : C ⟶ (K.cotensor J A).obj)

/-- A family admits a limit with vertex ℓ precisely when ℓ right represents its cones. -/
theorem limit_iff_rightRepresentedBy (ℓ : C ⟶ A) :
    (∃ ρ, IsLimit K J A (ofHom d) (ofHom ℓ) ρ) ↔
      CommaRightRepresentedBy K (K.cotensor J A).diagonal d ℓ :=
  (commaRightRepresentedBy_iff_exists_isAbsKan K _ _ _).symm

theorem hasLimit_iff_rightRepresentable :
    HasLimit K J A (ofHom d) ↔ CommaRightRepresentable K (K.cotensor J A).diagonal d :=
  exists_congr (limit_iff_rightRepresentedBy K J A d)

end DiagramLimits

namespace InternalConeRestriction

open InternalDiagramRestriction

variable [HasBinaryProducts D] {K : InfinityCosmos D} (P : CartesianClosed K)
    {T : D} (hT : IsTerminal T) (J A : D) (d : C ⟶ diagrams P J A)

/-- The fixed-vertex criterion for an internal diagram shape. -/
theorem limit_iff_rightRepresentedBy (ℓ : C ⟶ A) :
    (∃ ρ, IsLimit P hT (J := J) (A := A) (d := ofHom d) (s := ofHom ℓ) ρ) ↔
      CommaRightRepresentedBy K (constant P hT J A) d ℓ :=
  (commaRightRepresentedBy_iff_exists_isAbsKan K _ _ _).symm

theorem hasLimit_iff_rightRepresentable :
    (∃ (ℓ : of C ⟶ of A) (ρ : ℓ ≫ constant₂ P hT J A ⟶ ofHom d), IsLimit P hT ρ) ↔
      CommaRightRepresentable K (constant P hT J A) d :=
  exists_congr (limit_iff_rightRepresentedBy P hT J A d)

end InternalConeRestriction

variable {K} {A B : D} {f : B ⟶ A} {g : C ⟶ A} {r : C ⟶ B}

/-- Change the parameter of a right representation, keeping the actual composite. -/
theorem CommaRightRepresentedBy.restrict (H : CommaRightRepresentedBy K f g r) (h : X ⟶ C) :
    CommaRightRepresentedBy K f (h ≫ g) (h ≫ r) := by
  obtain ⟨ρ, ⟨a⟩⟩ := (commaRightRepresentedBy_iff_exists_isAbsKan K f g r).mp H
  apply (commaRightRepresentedBy_iff_exists_isAbsKan K _ _ _).mpr
  exact ⟨((RightLift.mk (ofHom r) ρ).whisker (ofHom h)).counit, ⟨restrictRight a (ofHom h)⟩⟩

/-- The same parameter acts on the first leg in the left representation. -/
theorem CommaLeftRepresentedBy.restrict (H : CommaLeftRepresentedBy K g f r) (h : X ⟶ C) :
    CommaLeftRepresentedBy K (h ≫ g) f (h ≫ r) := by
  obtain ⟨η, ⟨a⟩⟩ := (commaLeftRepresentedBy_iff_exists_isAbsKan K f g r).mp H
  apply (commaLeftRepresentedBy_iff_exists_isAbsKan K _ _ _).mpr
  exact ⟨((LeftLift.mk (ofHom r) η).whisker (ofHom h)).unit, ⟨restrictLeft a (ofHom h)⟩⟩

end LeanFormalizations.InfinityCosmos
