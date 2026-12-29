module

import RiehlVerity.InfinityCosmos.GeneralizedAdjunction

/-! Consume the actual comparison over the ordered product and at terminal probes. -/

open CategoryTheory Limits Bicategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.GeneralizedAdjunctionTests

open HomotopyTwoCategory GeneralizedAdjunction

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {A B X Y T : D} (f : B ⟶ A) (u : A ⟶ B) (a : X ⟶ A) (b : Y ⟶ B)

theorem ordered (d : Bicategory.Adjunction (ofHom f) (ofHom u)) :
    ∃ j : comma K b (a ≫ u) ⟶ comma K (b ≫ f) a,
      j ≫ commaP0 K (b ≫ f) a = commaP0 K b (a ≫ u) ∧
      j ≫ commaP1 K (b ≫ f) a = commaP1 K b (a ≫ u) ∧
      j ≫ commaMap K (b ≫ f) a f (𝟙 A) a (𝟙 A) b rfl (Category.comp_id _) =
        commaMap K b (a ≫ u) (𝟙 B) u a (𝟙 B) b (Category.comp_id _) rfl ≫
          (rightLiftingCommaSliceHom K f (𝟙 A) u d.counit).left := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  obtain ⟨e, h⟩ := transposing K f u a b d
  let k : commaSlice K b (a ≫ u) ⟶ commaSlice K (b ≫ f) a := e.hom
  have w : k.left ≫ commaProjection K (b ≫ f) a = commaProjection K b (a ≫ u) :=
    Slice.triangle k
  rw [commaProjection_eq_prod_lift, commaProjection_eq_prod_lift] at w
  refine ⟨k.left, ?_, ?_, h⟩
  · have h' := congrArg (· ≫ prod.snd) w
    erw [Category.assoc, prod.lift_snd, prod.lift_snd] at h'
    exact h'
  · have h' := congrArg (· ≫ prod.fst) w
    erw [Category.assoc, prod.lift_fst, prod.lift_fst] at h'
    exact h'

theorem counit (h : ∀ (X Y : D) (a : X ⟶ A) (b : Y ⟶ B),
    Nonempty (Bicategory.Equivalence (of (commaSlice K (b ≫ f) a))
      (of (commaSlice K b (a ≫ u))))) :
    ∃ ε : ofHom u ≫ ofHom f ⟶ 𝟙 (of A),
      Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom u) ε)) := by
  obtain ⟨d⟩ := (adjunction_iff K f u).mpr h
  exact ⟨d.counit, ⟨AbsoluteLiftingAdjunction.isAbsoluteRightKanLift d⟩⟩

theorem identity (a : X ⟶ A) (b : Y ⟶ A) :
    Nonempty (Bicategory.Equivalence (of (commaSlice K (b ≫ 𝟙 A) a))
      (of (commaSlice K b (a ≫ 𝟙 A)))) :=
  (adjunction_iff K (𝟙 A) (𝟙 A)).mp ⟨Bicategory.Adjunction.id (of A)⟩ X Y a b

theorem points (d : Bicategory.Adjunction (ofHom f) (ofHom u)) (hT : IsTerminal T)
    (x : T ⟶ A) (y : T ⟶ B) :
    IsDiscrete (mappingSpace K hT y (x ≫ u)) ∧ IsDiscrete (mappingSpace K hT (y ≫ f) x) ∧
    Nonempty (Bicategory.Equivalence (of (mappingSpace K hT y (x ≫ u)))
      (of (mappingSpace K hT (y ≫ f) x))) :=
  ⟨mappingSpace_isDiscrete K hT _ _, mappingSpace_isDiscrete K hT _ _,
    ⟨(mapping K f u hT x y d).choose⟩⟩

end LeanFormalizations.InfinityCosmos.GeneralizedAdjunctionTests
