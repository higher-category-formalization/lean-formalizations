module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Duality of horn lifting

Reversing each ordinal exchanges the left and right horns. HTT Remark 2.0.0.7
uses this involution to exchange the corresponding fibrations and anodyne maps.
It also preserves inner horns and hence inner fibrations.
-/

@[expose] public section

open CategoryTheory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The opposite of a horn inclusion is the inclusion of the horn with reversed index. -/
def opHornIso (n : ℕ) (i : Fin (n + 1)) :
    Arrow.mk (SSet.opFunctor.{u}.map (SSet.horn n i).ι) ≅
      Arrow.mk (SSet.horn.{u} n i.rev).ι := by
  let e := SSet.stdSimplex.opIso.{u} ⦋n⦌
  let A := (SSet.horn.{u} n i).op
  let B := A.preimage e.inv
  let j : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    SSet.Subcomplex.lift (A.ι ≫ e.hom) (by
      rw [← SSet.Subcomplex.image_eq_range, ← SSet.Subcomplex.preimage_inv,
        IsIso.inv_eq_of_hom_inv_id e.hom_inv_id])
  have hj : j ≫ B.ι = A.ι ≫ e.hom := SSet.Subcomplex.lift_ι _ _
  have hk : A.fromPreimage e.inv ≫ A.ι = B.ι ≫ e.inv := SSet.Subcomplex.fromPreimage_ι _ _
  let e' : (A : SSet.{u}) ≅ (B : SSet.{u}) :=
    { hom := j
      inv := A.fromPreimage e.inv
      hom_inv_id := (cancel_mono A.ι).1 (by
        rw [Category.assoc, hk, ← Category.assoc, hj, Category.assoc]
        simp)
      inv_hom_id := (cancel_mono B.ι).1 (by
        rw [Category.assoc, hj, ← Category.assoc, hk, Category.assoc]
        simp) }
  change Arrow.mk A.ι ≅ Arrow.mk (SSet.horn.{u} n i.rev).ι
  let h : B = SSet.horn n i.rev := SSet.op_horn i
  exact Arrow.isoMk' A.ι (SSet.horn n i.rev).ι (e' ≪≫ SSet.Subcomplex.eqToIso h) e (by
    rw [Iso.trans_hom, Category.assoc, SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι, hj])

/-- On the standard simplex, the inverse horn comparison reverses all vertex indices. -/
theorem opHornIso_inv_right (n : ℕ) (i : Fin (n + 1)) :
    (opHornIso.{u} n i).inv.right = (SSet.stdSimplex.opIso ⦋n⦌).inv :=
  rfl

private theorem hasLiftingProperty_opHorn_iff {X Y : SSet.{u}} (p : X ⟶ Y)
    (n : ℕ) (i : Fin (n + 1)) :
    HasLiftingProperty (SSet.horn n i.rev).ι (SSet.opFunctor.map p) ↔
      HasLiftingProperty (SSet.horn n i).ι p :=
  (HasLiftingProperty.iff_of_arrow_iso_left (opHornIso n i) _).symm.trans
    (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence _ _)

/-- Reversing simplices changes left fibrations into right fibrations and conversely. -/
theorem leftFibrations_iff_op_rightFibrations {X Y : SSet.{u}} (p : X ⟶ Y) :
    leftFibrations p ↔ rightFibrations (SSet.opFunctor.map p) := by
  constructor
  · intro h
    rintro _ _ _ @⟨n, i, hi⟩
    have hi' : i.rev < Fin.last (n + 1) := by
      rw [← Fin.rev_zero, Fin.rev_lt_rev]
      exact hi
    rw [← Fin.rev_rev i]
    exact (hasLiftingProperty_opHorn_iff p (n + 1) i.rev).2
      (h _ (leftHornInclusions.intro i.rev hi'))
  · intro h
    rintro _ _ _ @⟨n, i, hi⟩
    have hi' : 0 < i.rev := by
      rw [← Fin.rev_last, Fin.rev_lt_rev]
      exact hi
    exact (hasLiftingProperty_opHorn_iff p (n + 1) i).1 (h _ (rightHornInclusions.intro i.rev hi'))

private def opOpArrowIso {X Y : SSet.{u}} (p : X ⟶ Y) :
    Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map p)) ≅ Arrow.mk p :=
  Arrow.isoMk (SSet.opFunctorCompOpFunctorIso.app X) (SSet.opFunctorCompOpFunctorIso.app Y)
    (SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm

/-- A map is a right fibration exactly when its simplicial opposite is a left fibration. -/
theorem rightFibrations_iff_op_leftFibrations {X Y : SSet.{u}} (p : X ⟶ Y) :
    rightFibrations p ↔ leftFibrations (SSet.opFunctor.map p) :=
  (MorphismProperty.arrow_mk_iso_iff rightFibrations (opOpArrowIso p)).symm.trans
    (leftFibrations_iff_op_rightFibrations (SSet.opFunctor.map p)).symm

private theorem innerHornIndex_rev {n : ℕ} {i : Fin (n + 1)}
    (h0 : 0 < i) (hn : i < Fin.last n) : 0 < i.rev ∧ i.rev < Fin.last n := by
  constructor
  · rw [← Fin.rev_last, Fin.rev_lt_rev]
    exact hn
  · rw [← Fin.rev_zero, Fin.rev_lt_rev]
    exact h0

/-- The simplicial opposite preserves and reflects inner fibrations. -/
theorem innerFibrations_iff_op_innerFibrations {X Y : SSet.{u}} (p : X ⟶ Y) :
    SSet.innerFibrations p ↔ SSet.innerFibrations (SSet.opFunctor.map p) := by
  constructor
  · intro h
    rintro _ _ _ @⟨n, i, h0, hn⟩
    obtain ⟨h0', hn'⟩ := innerHornIndex_rev h0 hn
    rw [← Fin.rev_rev i]
    exact (hasLiftingProperty_opHorn_iff p (n + 2) i.rev).2
      (h _ (SSet.innerHornInclusions.intro i.rev h0' hn'))
  · intro h
    rintro _ _ _ @⟨n, i, h0, hn⟩
    obtain ⟨h0', hn'⟩ := innerHornIndex_rev h0 hn
    exact (hasLiftingProperty_opHorn_iff p (n + 2) i).1
      (h _ (SSet.innerHornInclusions.intro i.rev h0' hn'))

/-- The simplicial opposite preserves inner anodyne extensions. -/
theorem innerAnodyneExtensions_op {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.innerAnodyneExtensions f) :
    SSet.innerAnodyneExtensions (SSet.opFunctor.map f) := by
  intro A B p hp
  have hp' : SSet.innerFibrations (SSet.opFunctor.map p) := (innerFibrations_iff_op_innerFibrations p).1 hp
  have h := (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence _
    (SSet.opFunctor.map p)).2 (hf _ hp')
  let e : Arrow.mk (SSet.opFunctor.map (SSet.opFunctor.map p)) ≅ Arrow.mk p :=
    Arrow.isoMk (SSet.opFunctorCompOpFunctorIso.app A) (SSet.opFunctorCompOpFunctorIso.app B)
      (SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_right _ e).1 h

/-- The simplicial opposite of a quasicategory is a quasicategory. -/
theorem quasicategory_op {X : SSet.{u}} [SSet.Quasicategory X] : SSet.Quasicategory X.op := by
  let F := SSet.opEquivalence.{u}.functor
  let p := Limits.terminal.from X
  let t := Limits.terminalIsTerminal.isTerminalObj F
  exact (SSet.quasicategory_iff_of_isTerminal (F.map p) t).2
    ⟨(innerFibrations_iff_op_innerFibrations p).1 (SSet.mem_innerFibrations p)⟩

/-- Reversing simplices changes left anodyne maps into right anodyne maps and conversely. -/
theorem leftAnodyneExtensions_iff_op_rightAnodyneExtensions {A B : SSet.{u}} (i : A ⟶ B) :
    leftAnodyneExtensions i ↔ rightAnodyneExtensions (SSet.opFunctor.map i) := by
  constructor
  · intro h X Y p hp
    have hp' := (rightFibrations_iff_op_leftFibrations p).1 hp
    have h' := (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence i _).2 (h _ hp')
    exact (HasLiftingProperty.iff_of_arrow_iso_right _ (opOpArrowIso p)).1 h'
  · intro h X Y p hp
    exact (SSet.opEquivalence.functor.hasLiftingProperty_iff_of_isEquivalence i p).1
      (h _ ((leftFibrations_iff_op_rightFibrations p).1 hp))

-- Already in dimension one the horn at index zero is exchanged with the other horn.
example : Arrow.mk (SSet.opFunctor.{u}.map (SSet.horn 1 0).ι) ≅
    Arrow.mk (SSet.horn.{u} 1 1).ι :=
  opHornIso 1 0

example : rightAnodyneExtensions (SSet.opFunctor.{u}.map (SSet.horn 1 0).ι) :=
  (leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).1
    (by intro _ _ p hp; exact hp _ (leftHornInclusions.intro 0 (by decide)))

/-- Simplicial opposite preserves and reflects lifting against all monomorphisms. -/
theorem rlp_monomorphisms_op_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (SSet.opFunctor.map p) ↔ (monomorphisms SSet.{u}).rlp p := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  constructor
  · intro h A B i hi
    let : Mono i := hi
    exact (SSet.opFunctor.hasLiftingProperty_iff_of_isEquivalence i p).1
      (h (SSet.opFunctor.map i) inferInstance)
  · intro h A B i hi
    let : Mono i := hi
    have hh : HasLiftingProperty (SSet.opFunctor.map (SSet.opFunctor.map i)) (SSet.opFunctor.map p) :=
      (SSet.opFunctor.hasLiftingProperty_iff_of_isEquivalence (SSet.opFunctor.map i) p).2
        (h (SSet.opFunctor.map i) inferInstance)
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoOfNatIso SSet.opFunctorCompOpFunctorIso (Arrow.mk i)) _).1 hh

end LeanFormalizations.Quasicategories
