module

public import LeanFormalizations.Quasicategories.SimplicialLocalFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall

/-!
# The walking isomorphism test for ordinary isofibrations

Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 3.3.10.
The generator is the inclusion of the source into the walking isomorphism.
-/

public section

open CategoryTheory MorphismProperty
open LeanFormalizations.Quasicategories.SimplicialLocalFibration

universe u

namespace LeanFormalizations.OrdinaryIsofibrationGenerator

abbrev Point : Cat.{u, u} := Cat.of (Discrete (PUnit : Type u))

abbrev Interval : Cat.{u, u} := Cat.of (ULiftHom.{u} WalkingIso.{u})

/-- The generator picks the source of Mathlib's walking isomorphism. -/
@[expose] def source : Point.{u} ⟶ Interval.{u} :=
  (Discrete.functor fun _ => ULiftHom.objUp WalkingIso.zero).toCatHom

@[simp]
theorem source_obj (x : Point.{u}) :
    source.toFunctor.obj x = ULiftHom.objUp.{u, u} WalkingIso.zero.{u} := rfl

private abbrev point : Point.{u} := Discrete.mk PUnit.unit

private def pointAt {C : Cat.{u, u}} (x : C) : Point.{u} ⟶ C :=
  (Discrete.functor fun _ => x).toCatHom

private theorem point_ext {C : Cat.{u, u}} {a b : Point.{u} ⟶ C}
    (h : a.toFunctor.obj point = b.toFunctor.obj point) : a = b := by
  let : Subsingleton Point.{u} := inferInstanceAs (Subsingleton (Discrete (PUnit : Type u)))
  let : Subsingleton (point.{u} ⟶ point.{u}) :=
    inferInstanceAs (Subsingleton ((Discrete.mk (PUnit.unit : (PUnit : Type u))) ⟶
      Discrete.mk PUnit.unit))
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun x => ?_) ?_
  · obtain rfl : x = point := Subsingleton.elim _ _
    exact h
  intro x y f
  obtain rfl : x = point := Subsingleton.elim _ _
  obtain rfl : y = point := Subsingleton.elim _ _
  obtain rfl : f = 𝟙 point := Subsingleton.elim _ _
  simp

private abbrev up := ULiftHom.up.{0, u, u} (C := WalkingIso.{u})

private abbrev down := ULiftHom.down.{0, u, u} (C := WalkingIso.{u})

private theorem interval_ext {C : Cat.{u, u}} {a b : Interval.{u} ⟶ C}
    (h : up ⋙ a.toFunctor = up ⋙ b.toFunctor) : a = b := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext
    (fun x => Functor.congr_obj h (ULiftHom.objDown.{u, u} (C := WalkingIso.{u}) x)) ?_
  intro x y f
  exact Functor.congr_hom h f.down

set_option backward.isDefEq.respectTransparency false in
private theorem fromIso_comp_of_lift {C D : Cat.{u, u}} (p : C ⥤ D)
    {x x' : C} {y y' : D} (a : x ≅ x') (b : y ≅ y') [p.IsHomLift b.hom a.hom] :
    WalkingIso.fromIso.{u} a ⋙ p = WalkingIso.fromIso.{u} b := by
  have hy := IsHomLift.domain_eq p b.hom a.hom
  have hy' := IsHomLift.codomain_eq p b.hom a.hom
  subst y y'
  have he : p.mapIso a = b := by
    apply Iso.ext
    exact (IsHomLift.eq_of_isHomLift p b.hom a.hom).symm
  rw [← he]
  refine CategoryTheory.Functor.ext (fun z => by induction z <;> rfl) ?_
  intro s t f
  induction s <;> induction t <;> simp

/-- Lifting against the actual endpoint inclusion is equivalent to lifting
each supplied isomorphism, with the original source, target, and arrow. -/
theorem hasLiftingProperty_source_iff {C D : Cat.{u, u}} (p : C ⟶ D) :
    HasLiftingProperty source.{u} p ↔ LiftsIsomorphisms p.toFunctor := by
  constructor
  · intro hp x y e
    let a := pointAt x
    let b : Interval.{u} ⟶ D := (down ⋙ WalkingIso.fromIso.{u} e).toCatHom
    let sq : CommSq a source p b := ⟨by
      apply point_ext
      change p.toFunctor.obj x = (WalkingIso.fromIso.{u} e).obj WalkingIso.zero
      exact (WalkingIso.fromIso_zero.{u} e).symm⟩
    let G : WalkingIso.{u} ⥤ C := up ⋙ sq.lift.toFunctor
    have h0 : G.obj WalkingIso.zero = x :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.fac_left) point
    have h : p.toFunctor.IsHomLift e.hom (WalkingIso.toIso G).hom := by
      have lift {k : Interval.{u} ⟶ D} (hk : sq.lift ≫ p = k) :
          p.toFunctor.IsHomLift (k.toFunctor.map (up.map WalkingIso.iso.hom))
            (G.map WalkingIso.iso.hom) := by
        subst k
        exact IsHomLift.map _ _
      exact lift sq.fac_right
    exact ⟨G.obj WalkingIso.one, eqToIso h0.symm ≪≫ WalkingIso.toIso G,
      (IsHomLift.comp_eqToHom_lift_iff _ _ _ h0.symm).2 h⟩
  · intro hp
    constructor
    intro a b sq
    let G : WalkingIso.{u} ⥤ D := up ⋙ b.toFunctor
    let x := a.toFunctor.obj point
    have h0 : p.toFunctor.obj x = G.obj WalkingIso.zero :=
      Functor.congr_obj (congrArg Cat.Hom.toFunctor sq.w) point
    let e := WalkingIso.toIso G
    obtain ⟨x', f, hf⟩ := hp x (G.obj WalkingIso.one) (eqToIso h0 ≪≫ e)
    have : p.toFunctor.IsHomLift e.hom f.hom :=
      (IsHomLift.lift_eqToHom_comp_iff _ _ _ h0).1 hf
    let d : Interval.{u} ⟶ C := (down ⋙ WalkingIso.fromIso.{u} f).toCatHom
    refine CommSq.HasLift.mk' ⟨d, point_ext rfl, interval_ext ?_⟩
    change WalkingIso.fromIso.{u} f ⋙ p.toFunctor = G
    rw [fromIso_comp_of_lift p.toFunctor f e]
    exact WalkingIso.equiv.left_inv G

/-- The singleton generating family for ordinary isofibrations. -/
def generators : MorphismProperty Cat.{u, u} := ofHoms fun _ : Unit => source

instance : IsSmall.{0} generators.{u} :=
  isSmall_ofHoms.{0} (fun _ : Unit => source.{u})

theorem generators_rlp_iff {C D : Cat.{u, u}} (p : C ⟶ D) :
    generators.rlp p ↔ LiftsIsomorphisms p.toFunctor := by
  constructor
  · intro h
    exact (hasLiftingProperty_source_iff p).1 (h source ⟨()⟩)
  · intro h A B i hi
    obtain ⟨⟨⟩⟩ := hi
    exact (hasLiftingProperty_source_iff p).2 h

end LeanFormalizations.OrdinaryIsofibrationGenerator
