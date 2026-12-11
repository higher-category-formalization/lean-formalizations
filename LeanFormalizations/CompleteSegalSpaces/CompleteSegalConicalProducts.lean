module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalConicalPullbacks
public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalTerminal

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Conical products and products of Reedy fibrations

The complete Segal space inclusion creates products. All native
simplicial representables preserve them, so these products, including
the terminal object, are conical. The ambient Reedy right lifting class
is stable under products, which also gives stability for product morphisms
in the full subcategory. These are the product clauses in Riehl–Verity,
*Elements of ∞-Category Theory*, 1.2.1, A.5.3, E.1.1 and E.2.2.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Enriched Limits MorphismProperty
open scoped LeanFormalizations.CompleteSegalSpaces

universe u v

namespace LeanFormalizations.CompleteSegalSpaces

/-- The products created by the inclusion of complete Segal spaces are
conical for the zero-row enrichment. -/
instance completeSegalSpace_hasConicalLimitsOfShapeDiscrete (J : Type v)
    [HasLimitsOfShape (Discrete J) (Type u)] :
    HasConicalLimitsOfShape (Discrete J) SSet.{u} CompleteSegalSpace.{u} where
  hasConicalLimit F :=
    { toHasLimit := hasLimit_of_created F (ObjectProperty.ι IsCompleteSegalSpaceSpec)
      preservesLimit_eCoyoneda A := completeSegalSpace_preservesLimit_eCoyoneda F A }

private theorem isReedyFibration_of_discreteLimitMap {J : Type v}
    {X Y : Discrete J ⥤ BisimplicialSet.{u}} {cX : Cone X} {cY : Cone Y}
    (hX : IsLimit cX) (hY : IsLimit cY) (α : X ⟶ Y)
    (h : ∀ j, IsReedyFibration (α.app j)) (f : cX.pt ⟶ cY.pt)
    (hf : ∀ j, f ≫ cY.π.app j = cX.π.app j ≫ α.app j) :
    IsReedyFibration f :=
  (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp f).2
    (IsStableUnderLimitsOfShape.condition (W := reedyGeneratingTrivialCofibrations.rlp)
      X Y cX cY hX hY α
      (fun j ↦ (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp _).1 (h j))
      f hf)

/-- A product of Reedy fibrations is a Reedy fibration on the actual
ambient product morphism. -/
theorem isReedyFibration_piMap {J : Type v} {X Y : J → BisimplicialSet.{u}}
    [HasProduct X] [HasProduct Y] (f : ∀ j, X j ⟶ Y j) (h : ∀ j, IsReedyFibration (f j)) :
    IsReedyFibration (Limits.Pi.map f) := by
  refine isReedyFibration_of_discreteLimitMap
    (limit.isLimit (Discrete.functor X)) (limit.isLimit (Discrete.functor Y))
    (Discrete.natTrans (fun j ↦ f j.as)) (fun j ↦ h j.as) (Limits.Pi.map f) ?_
  rintro ⟨j⟩
  exact Limits.Pi.map_π f j

set_option backward.isDefEq.respectTransparency false in
/-- Products of Reedy fibrations in the complete Segal full subcategory
are Reedy on the actual underlying product morphism. -/
theorem completeSegalSpace_isReedyFibration_piMap {J : Type v}
    [HasLimitsOfShape (Discrete J) (Type u)] {X Y : J → CompleteSegalSpace.{u}}
    (f : ∀ j, X j ⟶ Y j) (h : ∀ j, IsReedyFibration (f j).hom) :
    IsReedyFibration (Limits.Pi.map f).hom := by
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let α : Discrete.functor X ⟶ Discrete.functor Y := Discrete.natTrans (fun j ↦ f j.as)
  refine isReedyFibration_of_discreteLimitMap
    (isLimitOfPreserves I (limit.isLimit (Discrete.functor X)))
    (isLimitOfPreserves I (limit.isLimit (Discrete.functor Y)))
    (Functor.whiskerRight α I) ?_ (I.map (Limits.Pi.map f)) ?_
  · intro j
    exact h j.as
  · rintro ⟨j⟩
    change I.map (Limits.Pi.map f) ≫ I.map (Limits.Pi.π Y j) = I.map (Limits.Pi.π X j) ≫ I.map (f j)
    rw [← I.map_comp, ← I.map_comp, Limits.Pi.map_π]

example : HasConicalTerminal SSet.{u} CompleteSegalSpace.{u} := inferInstance

-- The two product components forget a directed triangle factor over
-- the walking arrow. Test the actual product projections and the
-- represented product out of the nonterminal base.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := nerve (Fin 2)
    let A := nerve (Fin 3) ⨯ B
    let r : A ⟶ B := prod.snd
    let hr : SSet.quasicategoryIsofibrations r :=
      SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
        (SSet.quasicategoryIsofibrations_terminal_from (nerve (Fin 3)))
    letI : SSet.InnerFibration r := ((SSet.quasicategoryIsofibrations_iff r).1 hr).1
    let X := coherentNerveOnQCat.obj (⟨A, SSet.quasicategory_of_innerFibration r⟩ : SSet.QCat.{0})
    let Y := coherentNerveOnQCat.obj (⟨B, inferInstance⟩ : SSet.QCat.{0})
    let f : X ⟶ Y := ObjectProperty.homMk (coherentNerve.map r)
    let D := Discrete.functor (fun _ : Fin 2 ↦ X)
    IsReedyFibration (Limits.Pi.map (fun _ : Fin 2 ↦ f.hom)) ∧
      IsReedyFibration (Limits.Pi.map (fun _ : Fin 2 ↦ f)).hom ∧
      (∀ j : Fin 2, Limits.Pi.map (fun _ : Fin 2 ↦ f) ≫ Limits.Pi.π (fun _ : Fin 2 ↦ Y) j =
        Limits.Pi.π (fun _ : Fin 2 ↦ X) j ≫ f) ∧
      Nonempty (IsLimit ((eCoyoneda SSet.{0} Y).mapCone (limit.cone D))) := by
  intro B A r hr X Y f D
  have hf : IsReedyFibration f.hom := by
    change IsReedyFibration (coherentNerve.map r)
    exact coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hr
  exact ⟨isReedyFibration_piMap _ (fun _ ↦ hf), completeSegalSpace_isReedyFibration_piMap _ (fun _ ↦ hf),
    fun j ↦ Limits.Pi.map_π _ j, ⟨isLimitOfPreserves (eCoyoneda SSet.{0} Y) (limit.isLimit D)⟩⟩

end LeanFormalizations.CompleteSegalSpaces
