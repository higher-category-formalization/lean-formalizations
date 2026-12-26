module

public import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Admissible classes of fibrant objects

Cisinski, *Higher Categories and Homotopical Algebra*,
Definition 5.1.12 and Proposition 5.1.13. Brown factorization transfers
membership in an admissible class across weak equivalences between
fibrant presheaves. The same argument in the actual slice supplies the
fixed-base change of fibration class used in Proposition 5.1.21.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite

universe u v

namespace LeanFormalizations.Quasicategories

variable {C : Type u} [Category.{v} C] [ModelCategory C]

/-- An admissible class consists of fibrant objects, is closed under
retracts, and is closed under taking the source of a trivial fibration
whose target belongs to the class. -/
structure IsAdmissibleFibrantClass (P : ObjectProperty C) : Prop where
  isFibrant {X : C} : P X → IsFibrant X
  stableUnderRetracts : P.IsStableUnderRetracts
  of_trivialFibration {X Y : C} (p : X ⟶ Y) : trivialFibrations C p → P Y → P X

/-- Admissible membership is invariant under a weak equivalence between
fibrant objects when the target is cofibrant. -/
theorem IsAdmissibleFibrantClass.mem_iff_of_weakEquivalence {P : ObjectProperty C}
    (hP : IsAdmissibleFibrantClass P) {X Y : C} [IsFibrant X] [IsFibrant Y]
    [IsCofibrant Y] (f : X ⟶ Y) [WeakEquivalence f] : P X ↔ P Y := by
  let h : FibrantBrownFactorization f := Classical.arbitrary _
  let := hP.stableUnderRetracts
  have hp : trivialFibrations C h.p := by
    rw [mem_trivialFibrations_iff]
    exact ⟨inferInstance, inferInstance⟩
  have hr : trivialFibrations C h.r := by
    rw [mem_trivialFibrations_iff]
    exact ⟨inferInstance, inferInstance⟩
  have hc : cofibrations C (initial.to Y) := (cofibration_iff _).1 inferInstance
  have hl : HasLiftingProperty (initial.to Y) h.p := hasLiftingProperty_of_wfs _ _ hc hp
  let sq : CommSq (initial.to h.Z) (initial.to Y) h.p (𝟙 Y) := ⟨initial.hom_ext _ _⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  exact ⟨fun hx ↦ P.prop_of_retract ⟨l.l, h.p, l.fac_right⟩ (hP.of_trivialFibration h.r hr hx),
    fun hy ↦ P.prop_of_retract ⟨h.i, h.r, h.i_r⟩ (hP.of_trivialFibration h.p hp hy)⟩

private theorem presheafInitialMonoClass (I : Type u) [SmallCategory I] :
    InitialMonoClass (Iᵒᵖ ⥤ Type u) := by
  let empty : IsInitial ((Functor.const Iᵒᵖ).obj (PEmpty : Type u)) :=
    Functor.isInitialConst _ Types.isInitialPEmpty
  apply InitialMonoClass.of_isInitial empty
  intro Y
  apply (NatTrans.mono_iff_mono_app _).2
  intro a
  exact (CategoryTheory.mono_iff_injective _).2 (fun x _ _ ↦ PEmpty.elim x)

/-- An admissible class of fibrant presheaves is invariant under weak
equivalences between fibrant presheaves in a model with mono cofibrations. -/
theorem IsAdmissibleFibrantClass.mem_iff_of_presheafWeakEquivalence
    {I : Type u} [SmallCategory I] [ModelCategory (Iᵒᵖ ⥤ Type u)]
    (hC : cofibrations (Iᵒᵖ ⥤ Type u) = monomorphisms (Iᵒᵖ ⥤ Type u))
    {P : ObjectProperty (Iᵒᵖ ⥤ Type u)} (hP : IsAdmissibleFibrantClass P)
    {X Y : Iᵒᵖ ⥤ Type u} [IsFibrant X] [IsFibrant Y] (f : X ⟶ Y)
    [WeakEquivalence f] : P X ↔ P Y := by
  let := presheafInitialMonoClass I
  let : IsCofibrant Y := by
    rw [isCofibrant_iff, cofibration_iff, hC]
    exact initial.mono_from Y (initial.to Y)
  exact hP.mem_iff_of_weakEquivalence f

private theorem over_isFibrant {S : C} (X : Over S) (h : Fibration X.hom) : IsFibrant X := by
  let t : X ⟶ Over.mk (𝟙 S) := Over.homMk X.hom (Category.comp_id _)
  rw [isFibrant_iff_of_isTerminal t Over.mkIdTerminal, fibrations_over_iff]
  exact h

private theorem isAdmissibleFibrantClass_over {S : C} (F : MorphismProperty C)
    (hF : F ≤ fibrations C) (htF : trivialFibrations C ≤ F)
    [F.IsStableUnderRetracts] [F.IsStableUnderComposition] :
    IsAdmissibleFibrantClass (fun X : Over S ↦ F X.hom) where
  isFibrant {X} h := by
    exact over_isFibrant X ((fibration_iff _).2 (hF _ h))
  stableUnderRetracts := ⟨fun {X Y} h hY ↦ by
    let i : CategoryTheory.Arrow.mk X.hom ⟶ CategoryTheory.Arrow.mk Y.hom :=
      CategoryTheory.Arrow.homMk h.i.left (𝟙 S) (by simp)
    let r : CategoryTheory.Arrow.mk Y.hom ⟶ CategoryTheory.Arrow.mk X.hom :=
      CategoryTheory.Arrow.homMk h.r.left (𝟙 S) (by simp)
    apply F.of_retract (f := X.hom) (g := Y.hom) _ hY
    refine ⟨i, r, ?_⟩
    apply CategoryTheory.Arrow.hom_ext
    · exact congrArg (fun f : X ⟶ X ↦ f.left) h.retract
    · simp [i, r]⟩
  of_trivialFibration {X Y} f hf hY := by
    have hf' : trivialFibrations C f.left := hf
    simpa only [Over.w f] using F.comp_mem f.left Y.hom (htF _ hf') hY

/-- The fixed-base form used in Cisinski 5.1.21. Membership in the class
of the two given fibrations agrees along their weak equivalence over
the base. In a presheaf category the initial maps are monomorphisms. -/
theorem fibrationClass_mem_iff_of_weakEquivalence_over
    {I : Type u} [SmallCategory I] [ModelCategory (Iᵒᵖ ⥤ Type u)]
    (hC : cofibrations (Iᵒᵖ ⥤ Type u) = monomorphisms (Iᵒᵖ ⥤ Type u))
    (F : MorphismProperty (Iᵒᵖ ⥤ Type u))
    (hF : F ≤ fibrations (Iᵒᵖ ⥤ Type u)) (htF : trivialFibrations (Iᵒᵖ ⥤ Type u) ≤ F)
    [F.IsStableUnderRetracts] [F.IsStableUnderComposition]
    {S X Y : Iᵒᵖ ⥤ Type u} (p : X ⟶ S) (q : Y ⟶ S) [Fibration p] [Fibration q]
    (f : X ⟶ Y) (hf : f ≫ q = p) [WeakEquivalence f] : F p ↔ F q := by
  let g : Over.mk p ⟶ Over.mk q := Over.homMk f hf
  let : WeakEquivalence g := (weakEquivalences_over_iff S g).2 (show WeakEquivalence f from inferInstance)
  let : IsFibrant (Over.mk p) := over_isFibrant (Over.mk p) (show Fibration p from inferInstance)
  let : IsFibrant (Over.mk q) := over_isFibrant (Over.mk q) (show Fibration q from inferInstance)
  let := presheafInitialMonoClass I
  let a : Over.mk (initial.to S) ⟶ Over.mk q :=
    Over.homMk (initial.to Y) (initial.hom_ext _ _)
  have hA : IsInitial (Over.mk (initial.to S)) :=
    IsInitial.ofUniqueHom
      (fun B ↦ Over.homMk (initial.to B.left) (initial.hom_ext _ _))
      (fun _ _ ↦ Over.OverMorphism.ext (initial.hom_ext _ _))
  let : IsCofibrant (Over.mk q) := by
    rw [isCofibrant_iff_of_isInitial a hA, cofibrations_over_iff, cofibration_iff, hC]
    exact initial.mono_from Y (initial.to Y)
  exact (isAdmissibleFibrantClass_over F hF htF).mem_iff_of_weakEquivalence g

end LeanFormalizations.Quasicategories
