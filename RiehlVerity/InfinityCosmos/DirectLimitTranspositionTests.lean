module

import RiehlVerity.InfinityCosmos.DirectLimitTransposition

/-!
# Unique factorizations for the prescribed image cones at arbitrary parameters
-/

open CategoryTheory CategoryTheory.Limits Bicategory SimplicialCategory

universe u v

namespace LeanFormalizations.InfinityCosmos.DirectLimitTranspositionTests

open HomotopyTwoCategory AbsoluteLifting

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
    {A B : C} {D X : HomotopyTwoCategory C} {f : B ⟶ A} {u : A ⟶ B}
    (a : Bicategory.Adjunction (ofHom f) (ofHom u))

include a

section

open DiagramLimits SimplicialCotensor

variable {J : SSet.{v}}

example {d : D ⟶ diagrams K J A} {s : D ⟶ of A} {ρ : s ≫ constant K J A ⟶ d}
    (H : IsLimit K J A d s ρ) (h : X ⟶ D) (k : X ⟶ of B)
    (χ : k ≫ constant K J B ⟶ h ≫ d ≫ (action (K.cotensor J)).map (ofHom u)) :
    ∃! β : k ⟶ h ≫ s ≫ ofHom u,
      rightFactor (RightLift.mk (s ≫ ofHom u) (mapCone K J (ofHom u) ρ)) h k β = χ :=
  ((isAbsKan_iff_bijective_rightFactor _).mp (H.mapRightAdjointDirect a) X h k).existsUnique χ

example {d : D ⟶ diagrams K J B} {s : D ⟶ of B} {η : d ⟶ s ≫ constant K J B}
    (H : IsColimit K J B d s η) (h : X ⟶ D) (k : X ⟶ of A)
    (χ : h ≫ d ≫ (action (K.cotensor J)).map (ofHom f) ⟶ k ≫ constant K J A) :
    ∃! β : h ≫ s ≫ ofHom f ⟶ k,
      leftFactor (LeftLift.mk (s ≫ ofHom f) (mapCocone K J (ofHom f) η)) h k β = χ :=
  ((isAbsKan_iff_bijective_leftFactor _).mp (H.mapLeftAdjointDirect a) X h k).existsUnique χ

end

open InternalDiagramRestriction InternalConeRestriction InternalFullyFaithfulReflection

variable [HasBinaryProducts C] (S : CartesianClosed K) {T : C} (hT : IsTerminal T) {J : C}

example {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A} {ρ : s ≫ constant₂ S hT J A ⟶ d}
    (H : IsLimit S hT ρ) (h : X ⟶ D) (k : X ⟶ of B)
    (χ : k ≫ constant₂ S hT J B ⟶ h ≫ d ≫ powerMap₂ S J u) :
    ∃! β : k ⟶ h ≫ s ≫ ofHom u,
      rightFactor (RightLift.mk (s ≫ ofHom u) (mapCone S hT u ρ)) h k β = χ :=
  ((isAbsKan_iff_bijective_rightFactor _).mp
    (isLimit_mapRightAdjoint S hT H a) X h k).existsUnique χ

example {d : D ⟶ of (diagrams S J B)} {s : D ⟶ of B} {η : d ⟶ s ≫ constant₂ S hT J B}
    (H : IsColimit S hT η) (h : X ⟶ D) (k : X ⟶ of A)
    (χ : h ≫ d ≫ powerMap₂ S J f ⟶ k ≫ constant₂ S hT J A) :
    ∃! β : h ≫ s ≫ ofHom f ⟶ k,
      leftFactor (LeftLift.mk (s ≫ ofHom f) (mapCocone S hT f η)) h k β = χ :=
  ((isAbsKan_iff_bijective_leftFactor _).mp
    (isColimit_mapLeftAdjoint S hT H a) X h k).existsUnique χ

end LeanFormalizations.InfinityCosmos.DirectLimitTranspositionTests
