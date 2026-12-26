module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Isofibrations in an arbitrary 2-category

Riehl--Verity, Elements of Infinity-Category Theory, Definition B.4.4.
The actual specified invertible 2-cell with a specified boundary lift is
lifted, including strict equality of the remaining boundary and exact
readback after transport. This is defined representably using actual
postcomposition on all hom-categories. The two orientations agree.
-/

@[expose] public section

open CategoryTheory Bicategory

noncomputable section

namespace LeanFormalizations.BicategoricalIsofibration

universe u₁ u₂ v₁ v₂ u v w

section Ordinary

variable {C : Type u₁} [Category.{v₁} C]
  {E : Type u₂} [Category.{v₂} E]

/-- Lift a specified isomorphism with fixed source, strict target readback,
and exact image of the lifted isomorphism. -/
def LiftTarget (F : C ⥤ E) : Prop :=
  ∀ (s : C) (t : E) (α : F.obj s ≅ t),
    ∃ (s' : C) (h : F.obj s' = t) (β : s ≅ s'),
      F.mapIso β ≪≫ eqToIso h = α

/-- The other orientation, with fixed target instead. -/
def LiftSource (F : C ⥤ E) : Prop :=
  ∀ (s : C) (t : E) (α : t ≅ F.obj s),
    ∃ (s' : C) (h : F.obj s' = t) (β : s' ≅ s),
      (eqToIso h).symm ≪≫ F.mapIso β = α

theorem liftTarget_iff_liftSource (F : C ⥤ E) :
    LiftTarget F ↔ LiftSource F := by
  constructor
  · intro H s t α
    obtain ⟨s', h, β, e⟩ := H s t α.symm
    refine ⟨s', h, β.symm, ?_⟩
    simpa only [Iso.trans_symm, Functor.mapIso_symm, Iso.symm_symm_eq]
      using congrArg (fun i => i.symm) e
  · intro H s t α
    obtain ⟨s', h, β, e⟩ := H s t α.symm
    refine ⟨s', h, β.symm, ?_⟩
    simpa only [Iso.trans_symm, Functor.mapIso_symm, Iso.symm_symm_eq]
      using congrArg (fun i => i.symm) e

end Ordinary

section Representable

variable {D : Type u} [Bicategory.{w,v} D] {a b : D}

/-- Definition B.4.4, for every generalized object z. It applies as stated
to strict 2-categories and records the literal boundary equalities also
when used in a bicategory. -/
def IsIsofibration (f : b ⟶ a) : Prop :=
  ∀ z : D, LiftTarget (Bicategory.postcomp z f)

/-- The actual specified 2-cell and the strict target boundary of its
right whiskering, not an unspecified isomorphic substitute. -/
theorem isIsofibration_iff_target (f : b ⟶ a) :
    IsIsofibration f ↔
      ∀ (z : D) (y : z ⟶ b) (x : z ⟶ a) (α : y ≫ f ≅ x),
        ∃ (y' : z ⟶ b) (h : y' ≫ f = x) (β : y ≅ y'),
          Bicategory.whiskerRightIso β f ≪≫ eqToIso h = α :=
  Iff.rfl

/-- An equivalent literal lifting predicate for the opposite orientation. -/
theorem isIsofibration_iff_source (f : b ⟶ a) :
    IsIsofibration f ↔
      ∀ (z : D) (y : z ⟶ b) (x : z ⟶ a) (α : x ≅ y ≫ f),
        ∃ (y' : z ⟶ b) (h : y' ≫ f = x) (β : y' ≅ y),
          (eqToIso h).symm ≪≫ Bicategory.whiskerRightIso β f = α := by
  change (∀ z : D, LiftTarget (Bicategory.postcomp z f)) ↔
    (∀ z : D, LiftSource (Bicategory.postcomp z f))
  exact forall_congr' (fun z => liftTarget_iff_liftSource (Bicategory.postcomp z f))

/-- Identity 1-cells of a strict 2-category have actual lifts with exact
boundary and prescribed readback. Strictness is essential for the literal
equality of the lifted boundary used here. -/
theorem isIsofibration_id [Bicategory.Strict D] (b : D) :
    IsIsofibration (𝟙 b) := by
  apply (isIsofibration_iff_target (𝟙 b)).mpr
  intro z y x α
  refine ⟨x, Bicategory.Strict.comp_id (B := D) x, (ρ_ y).symm ≪≫ α, ?_⟩
  rw [← Bicategory.Strict.rightUnitor_eqToIso (B := D) x]
  apply Iso.ext
  change (((ρ_ y).inv ≫ α.hom) ▷ 𝟙 b) ≫ (ρ_ x).hom = α.hom
  rw [rightUnitor_naturality]
  simp

end Representable

end LeanFormalizations.BicategoricalIsofibration

end

end
