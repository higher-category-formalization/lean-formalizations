module

public import LeanFormalizations.Quasicategories.KappaRightExact
public import LeanFormalizations.Quasicategories.FibrationDuality

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!

# κ-left exact functors

HTT Remark 5.3.2.2 dualizes the right exactness test. A left exact functor
pulls back left fibrations with cofiltered domain to cofiltered simplicial
sets. Simplicial opposition exchanges the two tests, using its preservation
of the actual pullbacks and the natural isomorphism from double opposition.

-/

@[expose] public section

open CategoryTheory Limits MorphismProperty SSet

universe u v

namespace LeanFormalizations.Quasicategories

/-- A simplicial set is `κ`-cofiltered if its simplicial opposite is
`κ`-filtered. -/
abbrev IsKappaCofiltered (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  IsKappaFiltered C.op κ

/-- The dual of `κ`-right exactness (HTT Remark 5.3.2.2). -/
structure IsKappaLeftExact {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{v}) : Prop where
  sourceQuasicategory : C.Quasicategory
  targetQuasicategory : D.Quasicategory
  isRegular : κ.IsRegular
  baseChange {E : SSet.{u}} (p : E ⟶ D) (hp : leftFibrations p)
    (hE : IsKappaCofiltered E κ) : IsKappaCofiltered (pullback f p) κ

/-- Left exactness is `ℵ₀`-left exactness. -/
abbrev IsLeftExact {C D : SSet.{u}} (f : C ⟶ D) : Prop :=
  IsKappaLeftExact f Cardinal.aleph0.{u}

private theorem quasicategory_of_op {X : SSet.{u}} (h : X.op.Quasicategory) :
    X.Quasicategory := by
  have : ((opFunctor ⋙ opFunctor).obj X).Quasicategory := quasicategory_op (X := X.op)
  let e := (opFunctorCompOpFunctorIso.app X).inv
  have : InnerFibration e := ⟨rlp_of_isIso innerHornInclusions e⟩
  exact quasicategory_of_innerFibration e

/-- A map is `κ`-left exact exactly when its simplicial opposite is
`κ`-right exact (HTT Remark 5.3.2.2). -/
theorem isKappaLeftExact_iff_op_rightExact {C D : SSet.{u}} {κ : Cardinal.{v}}
    (f : C ⟶ D) : IsKappaLeftExact f κ ↔ IsKappaRightExact (opFunctor.map f) κ := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  constructor
  · intro h
    have := h.sourceQuasicategory
    have := h.targetQuasicategory
    refine ⟨quasicategory_op, quasicategory_op, h.isRegular, ?_⟩
    intro E p hp hE
    let eC := opFunctorCompOpFunctorIso.app C
    let eD := opFunctorCompOpFunctorIso.app D
    let p' := opFunctor.map p ≫ eD.hom
    have hp' : leftFibrations p' :=
      leftFibrations.comp_mem _ _ ((rightFibrations_iff_op_leftFibrations p).1 hp)
        (rlp_of_isIso leftHornInclusions _)
    have hE' : IsKappaCofiltered E.op κ :=
      (isKappaFiltered_iff_of_iso (opFunctorCompOpFunctorIso.app E) κ).2 hE
    have hpb : IsPullback
        (opFunctor.map (pullback.fst (opFunctor.map f) p) ≫ eC.hom)
        (opFunctor.map (pullback.snd (opFunctor.map f) p)) f p' :=
      ((IsPullback.of_hasPullback (opFunctor.map f) p).map opFunctor).of_iso
        (Iso.refl _) eC (Iso.refl _) eD (by simp) (by simp)
        (opFunctorCompOpFunctorIso.hom.naturality f) (by simp [p'])
    let e := (opFunctorCompOpFunctorIso.app (pullback (opFunctor.map f) p)).symm ≪≫
      opFunctor.mapIso hpb.isoPullback
    exact (isKappaFiltered_iff_of_iso e κ).2 (h.baseChange p' hp' hE')
  · intro h
    refine ⟨quasicategory_of_op h.sourceQuasicategory,
      quasicategory_of_op h.targetQuasicategory, h.isRegular, ?_⟩
    intro E p hp hE
    exact (isKappaFiltered_iff_of_iso (PreservesPullback.iso opFunctor f p) κ).2
      (h.baseChange (opFunctor.map p) ((leftFibrations_iff_op_rightFibrations p).1 hp) hE)

end LeanFormalizations.Quasicategories
