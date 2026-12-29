module

import RiehlVerity.InfinityCosmos.PointwiseDiagramLimits
import RiehlVerity.InfinityCosmos.InitialUniversalDiagrams

/-! Pointwise comparison with a second limit functor and tests at an initial element. -/

open CategoryTheory Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.PointwiseDiagramLimitsTests

open HomotopyTwoCategory AbsoluteLiftingAdjunction PointwiseDiagramLimits

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {K : InfinityCosmos C} (J W : SSet.{v}) {A T : C}

section

open DiagramLimits

/-- The natural isomorphism used in 4.4.12, retaining the interchange on the source. -/
theorem compareLimits (l : (K.cotensor J A).obj ⟶ A)
    (a : Bicategory.Adjunction (constant K J A) (ofHom l))
    {r : diagrams K J (K.cotensor W A).obj ⟶ of (K.cotensor W A).obj}
    (b : Bicategory.Adjunction (constant K J (K.cotensor W A).obj) r) :
    Nonempty (ofHom ((K.cotensor W (K.cotensor J A).obj).postcompose (K.cotensor W A) l) ≅
      ofHom ((cotensorCosmological K W).cotensorIso J A).hom ≫ r) := by
  obtain ⟨_, _, _, U⟩ := PointwiseDiagramLimits.cotensor K J W (𝟙 _) l
    ⟨isAbsoluteRightKanLift a⟩
  obtain ⟨i, _⟩ := U _ _ (isLimit_of_adjunction b _)
  rw [SimplicialCotensor.postcompose_id] at i
  erw [Category.id_comp] at i
  exact ⟨i⟩

/-- For a powered family, test the unique factorization at every probe. -/
theorem probes [Limits.HasBinaryProducts C] (S : CartesianClosed K) (B : C)
    (d : T ⟶ (K.cotensor J A).obj) (l : T ⟶ A)
    {ρ : ofHom l ≫ constant K J A ⟶ ofHom d}
    (H : IsLimit K J A (ofHom d) (ofHom l) ρ) :
    let X := (S.exponential B T).obj
    let Y := (S.exponential B A).obj
    let dB := ofHom ((S.exponential B T).action (S.exponential B (K.cotensor J A).obj)
      (𝟙 B) d) ≫ ofHom ((S.fixedExponentCosmological B).cotensorIso J A).hom
    let lB := ofHom ((S.exponential B T).action (S.exponential B A) (𝟙 B) l)
    ∃ σ : lB ≫ constant K J Y ⟶ dB,
      ∀ (Z : HomotopyTwoCategory C) (c : Z ⟶ of X) (b : Z ⟶ of Y)
        (χ : b ≫ constant K J Y ⟶ c ≫ dB), ∃! η : b ⟶ c ≫ lB,
          AbsoluteLifting.rightFactor (RightLift.mk lB σ) c b η = χ := by
  obtain ⟨σ, L, _⟩ := exponential K J d l H S B
  exact ⟨σ, fun Z c b χ ↦
    ((AbsoluteLifting.isAbsKan_iff_bijective_rightFactor _).mp L Z c b).existsUnique χ⟩

end

open Limits InitialUniversalDiagrams InternalDiagramRestriction InternalFullyFaithfulReflection

variable [HasBinaryProducts C] (S : CartesianClosed K) (B : C) (hT : IsTerminal T)
    (i : T ⟶ A) (a : Bicategory.Adjunction (ofHom i) (ofHom (hT.from A)))

include a

theorem internalIdentity :
    ∃ e : diagrams S B (diagrams S A A) ≅ diagrams S A (diagrams S B A),
      ∃ σ : powerMap₂ S B i ≫ constant₂ S hT A (diagrams S B A) ⟶
        powerMap₂ S B (identityDiagram S T A) ≫ ofHom e.hom, InternalConeRestriction.IsLimit S hT σ := by
  obtain ⟨e, _, σ, L, _⟩ := internalExponential S hT A B (identityDiagram S T A) i
    (initial_is_identity_limit hT i a S)
  exact ⟨e, σ, L⟩

theorem mixedIdentity :
    ∃ σ : ofHom ((K.cotensor W T).postcompose (K.cotensor W A) i) ≫
        constant₂ S hT A (K.cotensor W A).obj ⟶
        ofHom ((K.cotensor W T).postcompose (K.cotensor W (diagrams S A A))
          (identityDiagram S T A)) ≫ ofHom ((S.fixedExponentCosmological A).cotensorIso W A).inv,
      InternalConeRestriction.IsLimit S hT σ := by
  obtain ⟨σ, L, _⟩ := internalCotensor W S hT A (identityDiagram S T A) i
    (initial_is_identity_limit hT i a S)
  exact ⟨σ, L⟩

end LeanFormalizations.InfinityCosmos.PointwiseDiagramLimitsTests
