module

import RiehlVerity.InfinityCosmos.ConeRepresentability

/-!
# Factor cones and cocones uniquely after arbitrary change of parameter
-/

open CategoryTheory CategoryTheory.Limits Bicategory SimplicialCategory

universe u v

namespace LeanFormalizations.InfinityCosmos.ConeRepresentabilityTests

open HomotopyTwoCategory AbsoluteLifting

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {K : InfinityCosmos D}
    {C X A : D} (h : X ⟶ C) (s : C ⟶ A)

section

open DiagramLimits

variable {J : SSet.{v}} (d : C ⟶ (K.cotensor J A).obj)

theorem externalRight (H : CommaRightRepresentedBy K ((K.cotensor J A).diagonal) d s) :
    ∃ α : ofHom (h ≫ s) ≫ constant K J A ⟶ ofHom (h ≫ d),
      ∀ (Y : HomotopyTwoCategory D) (k : Y ⟶ of X) (b : Y ⟶ of A)
        (χ : b ≫ constant K J A ⟶ k ≫ ofHom (h ≫ d)),
      ∃! β : b ⟶ k ≫ ofHom (h ≫ s),
        rightFactor (RightLift.mk (ofHom (h ≫ s)) α) k b β = χ := by
  obtain ⟨α, ha⟩ := (limit_iff_rightRepresentedBy K J A (h ≫ d) (h ≫ s)).mpr (H.restrict h)
  exact ⟨α, fun Y k b χ ↦ ((isAbsKan_iff_bijective_rightFactor _).mp ha Y k b).existsUnique χ⟩

theorem externalLeft (H : CommaLeftRepresentedBy K d ((K.cotensor J A).diagonal) s) :
    ∃ α : ofHom (h ≫ d) ⟶ ofHom (h ≫ s) ≫ constant K J A,
      ∀ (Y : HomotopyTwoCategory D) (k : Y ⟶ of X) (b : Y ⟶ of A)
        (χ : k ≫ ofHom (h ≫ d) ⟶ b ≫ constant K J A),
      ∃! β : k ≫ ofHom (h ≫ s) ⟶ b,
        leftFactor (LeftLift.mk (ofHom (h ≫ s)) α) k b β = χ := by
  obtain ⟨α, ha⟩ := (colimit_iff_leftRepresentedBy K J A (h ≫ d) (h ≫ s)).mpr (H.restrict h)
  exact ⟨α, fun Y k b χ ↦ ((isAbsKan_iff_bijective_leftFactor _).mp ha Y k b).existsUnique χ⟩

open SimplicialCotensor
open scoped MonoidalCategory

/-- For the unit weight the same vertex simultaneously represents both sides. -/
theorem unitWeight (K : InfinityCosmos D) (A C : D)
    (d : C ⟶ (K.cotensor (𝟙_ SSet.{v}) A).obj) :
    let δ := (K.cotensor (𝟙_ SSet.{v}) A).diagonal
    ∃ s : C ⟶ A, CommaRightRepresentedBy K δ d s ∧ CommaLeftRepresentedBy K d δ s := by
  let U := SimplicialCotensor.unit A
  let T := K.cotensor (𝟙_ SSet.{v}) A
  let e : A ≅ T.obj := by
    change U.obj ≅ T.obj
    exact {
      hom := U.restrict T (𝟙 _)
      inv := T.restrict U (𝟙 _)
      hom_inv_id := by rw [← restrict_comp, Category.id_comp, restrict_id]
      inv_hom_id := by rw [← restrict_comp, Category.id_comp, restrict_id] }
  have he : e.hom = T.diagonal := by
    change U.restrict T (𝟙 _) = U.restrict T (CartesianMonoidalCategory.toUnit _)
    rw [CartesianMonoidalCategory.toUnit_unit]
  have : IsIso T.diagonal := he ▸ (inferInstance : IsIso e.hom)
  let E := equivalenceOfRepresentableEquivalence K
    (IsRepresentableEquivalence.of_isIso T.diagonal)
  refine ⟨d ≫ E.inv, (limit_iff_rightRepresentedBy K _ A d _).mp ?_,
    (colimit_iff_leftRepresentedBy K _ A d _).mp ?_⟩
  · exact ⟨_, isLimit_of_adjunction (K := K) (J := 𝟙_ SSet.{v}) E.adj (ofHom d)⟩
  · exact ⟨_, isColimit_of_adjunction (K := K) (J := 𝟙_ SSet.{v})
      (Bicategory.Equivalence.mkOfAdjointifyCounit E.counit.symm E.unit.symm).adj (ofHom d)⟩

end

open InternalDiagramRestriction InternalConeRestriction

variable [HasBinaryProducts D] (P : CartesianClosed K) {T : D} (hT : IsTerminal T)
    {J : D} (d : C ⟶ diagrams P J A)

theorem internalRight (H : CommaRightRepresentedBy K (constant P hT J A) d s) :
    ∃ α : ofHom (h ≫ s) ≫ constant₂ P hT J A ⟶ ofHom (h ≫ d),
      ∀ (Y : HomotopyTwoCategory D) (k : Y ⟶ of X) (b : Y ⟶ of A)
        (χ : b ≫ constant₂ P hT J A ⟶ k ≫ ofHom (h ≫ d)),
      ∃! β : b ⟶ k ≫ ofHom (h ≫ s),
        rightFactor (RightLift.mk (ofHom (h ≫ s)) α) k b β = χ := by
  obtain ⟨α, ha⟩ := (limit_iff_rightRepresentedBy P hT J A (h ≫ d) (h ≫ s)).mpr (H.restrict h)
  exact ⟨α, fun Y k b χ ↦ ((isAbsKan_iff_bijective_rightFactor _).mp ha Y k b).existsUnique χ⟩

theorem internalLeft (H : CommaLeftRepresentedBy K d (constant P hT J A) s) :
    ∃ α : ofHom (h ≫ d) ⟶ ofHom (h ≫ s) ≫ constant₂ P hT J A,
      ∀ (Y : HomotopyTwoCategory D) (k : Y ⟶ of X) (b : Y ⟶ of A)
        (χ : k ≫ ofHom (h ≫ d) ⟶ b ≫ constant₂ P hT J A),
      ∃! β : k ≫ ofHom (h ≫ s) ⟶ b,
        leftFactor (LeftLift.mk (ofHom (h ≫ s)) α) k b β = χ := by
  obtain ⟨α, ha⟩ := (colimit_iff_leftRepresentedBy P hT J A (h ≫ d) (h ≫ s)).mpr (H.restrict h)
  exact ⟨α, fun Y k b χ ↦ ((isAbsKan_iff_bijective_leftFactor _).mp ha Y k b).existsUnique χ⟩

end LeanFormalizations.InfinityCosmos.ConeRepresentabilityTests
