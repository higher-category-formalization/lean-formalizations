module

import RiehlVerity.InfinityCosmos.TensorCotensorAdjunction
import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts

/-!
# Evaluate the two functors separately and test them on a terminal target
-/

open CategoryTheory Bicategory SimplicialCategory Enriched

universe v u

namespace LeanFormalizations.InfinityCosmos.TensorCotensorAdjunctionTests

open HomotopyTwoCategory AbsoluteLifting TensorCotensorAdjunction DiagramLimits

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    (J : SSet.{v}) {A T : C} (hT : Limits.IsTerminal T)

section Vary

local notation "δ" => SimplicialCotensor.diagonal (K.cotensor J A)

variable (a x : T ⟶ A)

theorem left (l : A ⟶ A) (η : ofHom δ ⟶ ofHom l ≫ ofHom δ)
    (hl : IsColimit K J A (ofHom δ) (ofHom l) η) :
    Nonempty (Bicategory.Equivalence (of (mappingSpace K hT (a ≫ l) x))
      (of (K.cotensor J (mappingSpace K hT a x)).obj)) := by
  obtain ⟨hl⟩ := hl
  let t := (LeftLift.mk (ofHom l) η).whisker (ofHom a)
  obtain ⟨_, _, d, _⟩ := tensorMapping K J hT a x (a ≫ l) t.unit
    ⟨restrictLeft (t := LeftLift.mk (ofHom l) η) hl (ofHom a)⟩
  exact ⟨d⟩

theorem right (r : A ⟶ A) (ρ : ofHom r ≫ ofHom δ ⟶ ofHom δ)
    (hr : IsLimit K J A (ofHom δ) (ofHom r) ρ) :
    Nonempty (Bicategory.Equivalence (of (mappingSpace K hT x (a ≫ r)))
      (of (K.cotensor J (mappingSpace K hT x a)).obj)) := by
  obtain ⟨hr⟩ := hr
  let t := (RightLift.mk (ofHom r) ρ).whisker (ofHom a)
  obtain ⟨_, _, d, _⟩ := cotensorMapping K J hT a x (a ≫ r) t.counit
    ⟨restrictRight (t := RightLift.mk (ofHom r) ρ) hr (ofHom a)⟩
  exact ⟨d⟩

theorem pair (l r : A ⟶ A) (η : ofHom δ ⟶ ofHom l ≫ ofHom δ)
    (ρ : ofHom r ≫ ofHom δ ⟶ ofHom δ)
    (hl : IsColimit K J A (ofHom δ) (ofHom l) η)
    (hr : IsLimit K J A (ofHom δ) (ofHom r) ρ) :
    Nonempty (Bicategory.Adjunction (ofHom l) (ofHom r)) ∧
    Nonempty (Bicategory.Equivalence (of (mappingSpace K hT (a ≫ l) x))
      (of (K.cotensor J (mappingSpace K hT a x)).obj)) ∧
    Nonempty (Bicategory.Equivalence (of (mappingSpace K hT a (x ≫ r)))
      (of (K.cotensor J (mappingSpace K hT a x)).obj)) :=
  ⟨adjunction K J l r η ρ hl hr, left K J hT a x l η hl, right K J hT x a r ρ hr⟩

end Vary

local notation "δ" => SimplicialCotensor.diagonal (K.cotensor J T)

theorem terminal :
    Nonempty (Bicategory.Equivalence (of (mappingSpace K hT (𝟙 T) (𝟙 T)))
      (of (K.cotensor J (mappingSpace K hT (𝟙 T) (𝟙 T))).obj)) := by
  let := (cotensorCosmological K J).preservesTerminal
  let ht : Limits.IsTerminal (K.cotensor J T).obj :=
    Limits.IsTerminal.isTerminalObj (underlyingFunctor (cotensorCosmological K J).enriched) T hT
  let η := (Bicategory.leftUnitor (ofHom δ)).inv
  let ρ := (Bicategory.leftUnitor (ofHom δ)).hom
  have hl : IsColimit K J T (ofHom δ) (ofHom (𝟙 T)) η := by
    apply (isAbsKan_iff_bijective_leftFactor _).mpr
    intro X h k
    let := terminalTwoCellUnique K hT X (h ≫ (LeftLift.mk (ofHom (𝟙 T)) η).lift) k
    let := terminalTwoCellUnique K ht X (h ≫ ofHom δ) (k ≫ ofHom δ)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have hr : IsLimit K J T (ofHom δ) (ofHom (𝟙 T)) ρ := by
    apply (isAbsKan_iff_bijective_rightFactor _).mpr
    intro X h k
    let := terminalTwoCellUnique K hT X k (h ≫ (RightLift.mk (ofHom (𝟙 T)) ρ).lift)
    let := terminalTwoCellUnique K ht X (k ≫ ofHom δ) (h ≫ ofHom δ)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  simpa only [Category.id_comp] using
    (pair K J hT (𝟙 T) (𝟙 T) (𝟙 T) (𝟙 T) η ρ hl hr).2.1

end LeanFormalizations.InfinityCosmos.TensorCotensorAdjunctionTests
