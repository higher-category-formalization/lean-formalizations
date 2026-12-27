module

import LeanFormalizations.Quasicategories.WFSAdjunctionCriterion
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory MonoidalCategory MorphismProperty Opposite

namespace LeanFormalizations.Quasicategories.WFSAdjunctionCriterionTests

-- This tests the original pair of class maps, with the two WFS hypotheses,
-- rather than replacing the adjunction by a category equivalence.
example {C D : Type} [Category C] [Category D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    (A B : MorphismProperty C) (A' B' : MorphismProperty D)
    [IsWeakFactorizationSystem A B] [IsWeakFactorizationSystem A' B']
    (h : ∀ {X Y : C} (f : X ⟶ Y), A f → A' (F.map f)) :
    ∀ {X Y : D} (p : X ⟶ Y), B' p → B (G.map p) := by
  have hh : A ≤ A'.inverseImage F := by
    intro X Y i hi
    exact h i hi
  intro X Y p hp
  exact (weakFactorizationSystem_leftMap_iff_rightMap adj A B A' B').1 hh p hp

private def pointInclusion : PEmpty ⟶ PUnit :=
  ↾PEmpty.elim

private def forgetBool : Bool ⟶ PUnit :=
  ↾fun _ ↦ PUnit.unit

-- A moving genuine Type adjunction (Bool × -) ⊣ (Bool → -).
-- On the left the inclusion has empty domain and two points in its
-- codomain; the right map forgetBool is nonidentity and surjective.
private theorem tensorPoint_hasLift :
    HasLiftingProperty ((tensorLeft Bool).map pointInclusion) forgetBool := by
  constructor
  intro a b sq
  exact CommSq.HasLift.mk' ⟨↾fun _ ↦ false, by
    ext x
    exact x.2.elim, by
    ext x⟩

example :
    HasLiftingProperty pointInclusion ((coyoneda.obj (op Bool)).map forgetBool) :=
  ((Types.tensorProductAdjunction Bool).hasLiftingProperty_iff
    pointInclusion forgetBool).1 tensorPoint_hasLift

-- Replace forgetBool by the map ∅ → *. The same two-point codomain
-- makes a lift impossible, as witnessed by the point (true, *).
private theorem tensorPoint_not_hasLift :
    ¬ HasLiftingProperty ((tensorLeft Bool).map pointInclusion) pointInclusion := by
  intro h
  let a : (tensorLeft Bool).obj PEmpty ⟶ PEmpty := ↾fun x ↦ x.2.elim
  let b : (tensorLeft Bool).obj PUnit ⟶ PUnit := ↾fun _ ↦ PUnit.unit
  have sq : CommSq a ((tensorLeft Bool).map pointInclusion) pointInclusion b := by
    constructor
    ext x
  obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
  exact (l.l (true, PUnit.unit)).elim

example :
    ¬ HasLiftingProperty pointInclusion ((coyoneda.obj (op Bool)).map pointInclusion) :=
  fun h ↦ tensorPoint_not_hasLift
    (((Types.tensorProductAdjunction Bool).hasLiftingProperty_iff
      pointInclusion pointInclusion).2 h)

#print axioms weakFactorizationSystem_leftMap_iff_rightMap
#print axioms tensorPoint_hasLift
#print axioms tensorPoint_not_hasLift

end LeanFormalizations.Quasicategories.WFSAdjunctionCriterionTests

-- Riehl–Verity C.2.6(i) and C.2.iii: the original mate-square/diagonal regression.
open CategoryTheory MonoidalCategory

universe u v u' v'

namespace RVC26MateSquare

section

variable {M : Type u} {N : Type u'} [Category.{v} M] [Category.{v'} N]
    {F : M ⥤ N} {U : N ⥤ M} (adj : F ⊣ U)
    {A B : M} {X Y : N} {l : A ⟶ B} {r : X ⟶ Y}
    {f : F.obj A ⟶ X} {g : F.obj B ⟶ Y}
    (sq : CommSq f (F.map l) r g)

-- Actual square transpose and both boundary maps.
example : CommSq (adj.homEquiv A X f) l (U.map r) (adj.homEquiv B Y g) :=
  sq.right_adjoint adj

-- The specified original diagonal maps to its own adjunct, not just some lift.
example (k : sq.LiftStruct) :
    (sq.rightAdjointLiftStructEquiv adj k).l = adj.homEquiv B X k.l := rfl

example (k : sq.LiftStruct) :
    l ≫ (sq.rightAdjointLiftStructEquiv adj k).l = adj.homEquiv A X f :=
  (sq.rightAdjointLiftStructEquiv adj k).fac_left

example (k : sq.LiftStruct) :
    (sq.rightAdjointLiftStructEquiv adj k).l ≫ U.map r = adj.homEquiv B Y g :=
  (sq.rightAdjointLiftStructEquiv adj k).fac_right

example (k : (sq.right_adjoint adj).LiftStruct) :
    ((sq.rightAdjointLiftStructEquiv adj).symm k).l =
      (adj.homEquiv B X).symm k.l := rfl

example (k : sq.LiftStruct) :
    (sq.rightAdjointLiftStructEquiv adj).symm (sq.rightAdjointLiftStructEquiv adj k) = k :=
  (sq.rightAdjointLiftStructEquiv adj).symm_apply_apply k

example : (sq.right_adjoint adj).HasLift ↔ sq.HasLift :=
  sq.right_adjoint_hasLift_iff adj

example : HasLiftingProperty (F.map l) r ↔ HasLiftingProperty l (U.map r) :=
  adj.hasLiftingProperty_iff l r

end

-- A literal moving square for Bool×− ⊣ (Bool→−), using nonidentity diagonal.
private abbrev L := tensorLeft (Bool : Type)
private abbrev adjBool := Types.tensorProductAdjunction (Bool : Type)

private def i : (Unit : Type) ⟶ Bool := ↾fun _ ↦ false
private def r : (Bool × Bool : Type) ⟶ Bool := ↾Prod.snd
private def k : (Bool × Bool : Type) ⟶ Bool × Bool := ↾fun x ↦ (!x.1, x.2)

private theorem square : CommSq (L.map i ≫ k) (L.map i) r (k ≫ r) :=
  ⟨Category.assoc _ _ _⟩

private def lift : square.LiftStruct where
  l := k
  fac_left := rfl
  fac_right := rfl

private def mateDiagonal : Bool ⟶ (Bool ⟶ Bool × Bool) :=
  (square.rightAdjointLiftStructEquiv adjBool lift).l

-- Evaluate the actual adjoint diagonal at different ordered pairs.
-- First argument is the original B-index, then the product parameter.
example : mateDiagonal true false =
    (true, true) := rfl

example : mateDiagonal false true =
    (false, false) := rfl

example : mateDiagonal true false ≠
    mateDiagonal false true := by
  intro h
  have h' : (true : Bool) = false := congrArg Prod.snd h
  exact (by decide : (true : Bool) ≠ false) h'

example :
    (square.rightAdjointLiftStructEquiv adjBool).symm
      (square.rightAdjointLiftStructEquiv adjBool lift) = lift :=
  (square.rightAdjointLiftStructEquiv adjBool).symm_apply_apply lift

end RVC26MateSquare

#check CategoryTheory.CommSq.right_adjoint
#check CategoryTheory.CommSq.rightAdjointLiftStructEquiv
#check CategoryTheory.CommSq.right_adjoint_hasLift_iff
#check CategoryTheory.Adjunction.hasLiftingProperty_iff
#print axioms CategoryTheory.CommSq.right_adjoint
#print axioms CategoryTheory.CommSq.rightAdjointLiftStructEquiv
#print axioms CategoryTheory.CommSq.right_adjoint_hasLift_iff
#print axioms CategoryTheory.Adjunction.hasLiftingProperty_iff
