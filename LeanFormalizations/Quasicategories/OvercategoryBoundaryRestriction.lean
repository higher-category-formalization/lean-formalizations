module

public import LeanFormalizations.Quasicategories.OvercategoryJoinLifting
public import LeanFormalizations.Quasicategories.LeftRightFibrations

import LeanFormalizations.Quasicategories.InitialObjects
import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
import LeanFormalizations.Quasicategories.StandardBoundaryHornJoinPushout
import LeanFormalizations.Quasicategories.ZeroBoundaryHornJoinPushout
import LeanFormalizations.Quasicategories.FibrationDuality
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Boundary restriction of simplicial overcategories

Restriction of a simplex diagram to its boundary gives a right fibration
of overcategories. The proof reverses the known boundary–left-horn join
pushout, keeping both joined maps, then uses the join–slice lifting
comparison. The empty boundary of the zero-simplex uses its own join
pushout. This is the boundary case of the slice restriction used in the
outer-horn argument, in the setting of Riehl–Verity Definition 1.1.13
and HTT §2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem simplicialJoin_isPushout_op
    {A A' B B' P : SSet.{u}} (i : A ⟶ A') (j : B ⟶ B')
    {s : simplicialJoin A B' ⟶ P} {t : simplicialJoin A' B ⟶ P}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (i ×ₘ 𝟙 B)) s t) :
    IsPushout
      (simplicialJoinBifunctor.map (SSet.opFunctor.map j ×ₘ 𝟙 (SSet.opFunctor.obj A)))
      (simplicialJoinBifunctor.map (𝟙 (SSet.opFunctor.obj B) ×ₘ SSet.opFunctor.map i))
      ((simplicialJoinOpIso A B').inv ≫ SSet.opFunctor.map s)
      ((simplicialJoinOpIso A' B).inv ≫ SSet.opFunctor.map t) := by
  let : PreservesColimits SSet.opFunctor := SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  refine (SSet.opFunctor.map_isPushout po).of_iso (simplicialJoinOpIso A B)
    (simplicialJoinOpIso A B') (simplicialJoinOpIso A' B) (Iso.refl _) ?_ ?_ ?_ ?_
  · have h := simplicialJoinOpIso_naturality (𝟙 A) j
    rw [SSet.opFunctor.map_id] at h
    exact h
  · have h := simplicialJoinOpIso_naturality i (𝟙 B)
    rw [SSet.opFunctor.map_id] at h
    exact h
  · simp
  · simp

private theorem simplicialJoin_isPushout_of_arrow_iso
    {A A' B B' C C' D D' P : SSet.{u}} {i : A ⟶ A'} {j : B ⟶ B'}
    {i' : C ⟶ C'} {j' : D ⟶ D'} (ei : Arrow.mk i ≅ Arrow.mk i')
    (ej : Arrow.mk j ≅ Arrow.mk j')
    {s : simplicialJoin A B' ⟶ P} {t : simplicialJoin A' B ⟶ P}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (i ×ₘ 𝟙 B)) s t) :
    IsPushout (simplicialJoinBifunctor.map (𝟙 C ×ₘ j'))
      (simplicialJoinBifunctor.map (i' ×ₘ 𝟙 D))
      ((simplicialJoinBifunctor.mapIso ((Arrow.leftFunc.mapIso ei).prod
        (Arrow.rightFunc.mapIso ej))).inv ≫ s)
      ((simplicialJoinBifunctor.mapIso ((Arrow.rightFunc.mapIso ei).prod
        (Arrow.leftFunc.mapIso ej))).inv ≫ t) := by
  let a := simplicialJoinBifunctor.mapIso ((Arrow.leftFunc.mapIso ei).prod (Arrow.leftFunc.mapIso ej))
  let b := simplicialJoinBifunctor.mapIso ((Arrow.leftFunc.mapIso ei).prod (Arrow.rightFunc.mapIso ej))
  let c := simplicialJoinBifunctor.mapIso ((Arrow.rightFunc.mapIso ei).prod (Arrow.leftFunc.mapIso ej))
  refine po.of_iso a b c (Iso.refl _) ?_ ?_ ?_ ?_
  · change simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫
      simplicialJoinBifunctor.map (ei.hom.left ×ₘ ej.hom.right) =
        simplicialJoinBifunctor.map (ei.hom.left ×ₘ ej.hom.left) ≫
          simplicialJoinBifunctor.map (𝟙 C ×ₘ j')
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (by simp) ej.hom.w.symm)
  · change simplicialJoinBifunctor.map (i ×ₘ 𝟙 B) ≫
      simplicialJoinBifunctor.map (ei.hom.right ×ₘ ej.hom.left) =
        simplicialJoinBifunctor.map (ei.hom.left ×ₘ ej.hom.left) ≫
          simplicialJoinBifunctor.map (i' ×ₘ 𝟙 D)
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext ei.hom.w.symm (by simp))
  · change s ≫ 𝟙 P = b.hom ≫ b.inv ≫ s
    simp
  · change t ≫ 𝟙 P = c.hom ≫ c.inv ≫ t
    simp

private theorem simplicialJoin_arrowIso_comm
    {A A' B B' C C' D D' : SSet.{u}} {i : A ⟶ A'} {j : B ⟶ B'}
    {i' : C ⟶ C'} {j' : D ⟶ D'} (ei : Arrow.mk i ≅ Arrow.mk i')
    (ej : Arrow.mk j ≅ Arrow.mk j') :
    simplicialJoinBifunctor.map (i ×ₘ j) ≫
      (simplicialJoinBifunctor.mapIso
        ((Arrow.rightFunc.mapIso ei).prod (Arrow.rightFunc.mapIso ej))).hom =
    (simplicialJoinBifunctor.mapIso
      ((Arrow.leftFunc.mapIso ei).prod (Arrow.leftFunc.mapIso ej))).hom ≫
      simplicialJoinBifunctor.map (i' ×ₘ j') := by
  change simplicialJoinBifunctor.map (i ×ₘ j) ≫
      simplicialJoinBifunctor.map (ei.hom.right ×ₘ ej.hom.right) =
    simplicialJoinBifunctor.map (ei.hom.left ×ₘ ej.hom.left) ≫
      simplicialJoinBifunctor.map (i' ×ₘ j')
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map (Prod.ext ei.hom.w.symm ej.hom.w.symm)

private def identityArrowIso {X Y : SSet.{u}} (e : X ≅ Y) :
    Arrow.mk (𝟙 X) ≅ Arrow.mk (𝟙 Y) :=
  Arrow.isoMk e e (by simp)

private theorem hasLiftingProperty_leftJoinExtensionsRestrict_of_op_isPushout
    {A A' B B' K L U V P X : SSet.{u}} [SSet.Quasicategory X]
    {a : A ⟶ A'} {b : B ⟶ B'} {i : U ⟶ V} {j : K ⟶ L}
    (ei : Arrow.mk (SSet.opFunctor.map b) ≅ Arrow.mk i)
    (ej : Arrow.mk (SSet.opFunctor.map a) ≅ Arrow.mk j)
    (p : L ⟶ X)
    {s : simplicialJoin A B' ⟶ P} {t : simplicialJoin A' B ⟶ P}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ b))
      (simplicialJoinBifunctor.map (a ×ₘ 𝟙 B)) s t)
    {q : P ⟶ simplicialJoin A' B'}
    (hs : s ≫ q = simplicialJoinBifunctor.map (a ×ₘ 𝟙 B'))
    (ht : t ≫ q = simplicialJoinBifunctor.map (𝟙 A' ×ₘ b))
    (hq : SSet.innerAnodyneExtensions (SSet.opFunctor.map q)) :
    HasLiftingProperty i (leftJoinExtensionsRestrict j p) := by
  let F := SSet.opFunctor.{u}
  let e₁ := simplicialJoinOpIso A B'
  let e₂ := simplicialJoinOpIso A' B
  let e₃ := simplicialJoinOpIso A' B'
  let j₁ := simplicialJoinBifunctor.mapIso ((Arrow.rightFunc.mapIso ei).prod (Arrow.leftFunc.mapIso ej))
  let j₂ := simplicialJoinBifunctor.mapIso ((Arrow.leftFunc.mapIso ei).prod (Arrow.rightFunc.mapIso ej))
  let j₃ := simplicialJoinBifunctor.mapIso ((Arrow.rightFunc.mapIso ei).prod (Arrow.rightFunc.mapIso ej))
  let s' := j₁.inv ≫ e₁.inv ≫ F.map s
  let t' := j₂.inv ≫ e₂.inv ≫ F.map t
  let q' := F.map q ≫ e₃.hom ≫ j₃.hom
  have hp : IsPushout
      (simplicialJoinBifunctor.map (𝟙 U ×ₘ j))
      (simplicialJoinBifunctor.map (i ×ₘ 𝟙 K)) t' s' :=
    simplicialJoin_isPushout_of_arrow_iso ei ej (simplicialJoin_isPushout_op a b po).flip
  have eq₁ : (simplicialJoinBifunctor.map (𝟙 (F.obj B') ×ₘ F.map a)) ≫ j₃.hom =
      j₁.hom ≫ simplicialJoinBifunctor.map (𝟙 V ×ₘ j) :=
    simplicialJoin_arrowIso_comm (identityArrowIso (Arrow.rightFunc.mapIso ei)) ej
  have eq₂ : (simplicialJoinBifunctor.map (F.map b ×ₘ 𝟙 (F.obj A'))) ≫ j₃.hom =
      j₂.hom ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 L) :=
    simplicialJoin_arrowIso_comm ei (identityArrowIso (Arrow.rightFunc.mapIso ej))
  have hs' : s' ≫ q' = simplicialJoinBifunctor.map (𝟙 V ×ₘ j) := by
    have hn := simplicialJoinOpIso_naturality a (𝟙 B')
    rw [F.map_id] at hn
    dsimp only [s', q', e₁, e₃, F]
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, hs, reassoc_of% hn, Iso.inv_hom_id_assoc, eq₁,
      Iso.inv_hom_id_assoc]
  have ht' : t' ≫ q' = simplicialJoinBifunctor.map (i ×ₘ 𝟙 L) := by
    have hn := simplicialJoinOpIso_naturality (𝟙 A') b
    rw [F.map_id] at hn
    dsimp only [t', q', e₂, e₃, F]
    simp only [Category.assoc]
    rw [← F.map_comp_assoc, ht, reassoc_of% hn, Iso.inv_hom_id_assoc, eq₂,
      Iso.inv_hom_id_assoc]
  have hq' : SSet.innerAnodyneExtensions q' := by
    dsimp only [q']
    rwa [SSet.innerAnodyneExtensions.cancel_right_of_respectsIso]
  exact hasLiftingProperty_leftJoinExtensionsRestrict_of_isPushout i j p hp ht' hs' hq'

private def opBoundaryArrowIso (n : ℕ) :
    Arrow.mk (SSet.opFunctor.{u}.map (SSet.boundary n).ι) ≅ Arrow.mk (SSet.boundary n).ι :=
  Arrow.isoMk (opBoundaryIso n) (SSet.stdSimplex.opIso ⦋n⦌) (opBoundaryIso_hom_ι n)

private theorem innerAnodyneExtensions_op {X Y : SSet.{u}} {f : X ⟶ Y}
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

/-- Restriction from a standard-simplex diagram to its boundary induces a right
fibration of simplicial overcategories. -/
theorem rightFibrations_leftJoinExtensionsRestrict_boundary
    {X : SSet.{u}} [SSet.Quasicategory X] (n : ℕ) (p : (Δ[n] : SSet.{u}) ⟶ X) :
    rightFibrations (leftJoinExtensionsRestrict (SSet.boundary n).ι p) := by
  rintro _ _ _ @⟨m, i, hi⟩
  have hi' : i.rev < Fin.last (m + 1) := by
    rw [← Fin.rev_zero, Fin.rev_lt_rev]
    exact hi
  let e : Arrow.mk (SSet.opFunctor.map (SSet.horn (m + 1) i.rev).ι) ≅
      Arrow.mk (SSet.horn (m + 1) i).ι :=
    opHornIso (m + 1) i.rev ≪≫
      eqToIso (congrArg (fun k ↦ Arrow.mk (SSet.horn.{u} (m + 1) k).ι) (Fin.rev_rev i))
  cases n with
  | zero =>
    let shape := prefixPointJoinStdIso.{u} (m + 1)
    let q := (SSet.horn (m + 2) i.rev.succ).ι ≫ shape.inv
    refine hasLiftingProperty_leftJoinExtensionsRestrict_of_op_isPushout e (opBoundaryArrowIso 0)
      p (zeroBoundaryHornJoin_isPushout i.rev).flip (q := q) ?_ ?_
      (innerAnodyneExtensions_op (zeroBoundaryHornJoin_innerAnodyne i.rev hi'))
    · dsimp only [q, shape]
      rw [← Category.assoc, zeroBoundaryJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · dsimp only [q, shape]
      rw [← Category.assoc, prefixPointJoinHornToHorn_ι, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
  | succ n =>
    let shape := standardBoundaryHornJoinIso.{u} n m
    let q := (SSet.horn (n + m + 3) (standardBoundaryHornJoinIndex (m := n) i.rev)).ι ≫ shape.inv
    refine hasLiftingProperty_leftJoinExtensionsRestrict_of_op_isPushout e (opBoundaryArrowIso (n + 1))
      p (standardBoundaryHornJoin_isPushout (m := n) i.rev) (q := q) ?_ ?_
      (innerAnodyneExtensions_op (standardBoundaryHornJoin_innerAnodyne (m := n) i.rev hi'))
    · dsimp only [q, shape]
      rw [← Category.assoc, standardBoundaryJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · dsimp only [q, shape]
      rw [← Category.assoc, standardHornJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]

-- Restriction of the nonconstant walking-isomorphism edge to both endpoints.
example : HasLiftingProperty (SSet.horn 2 (2 : Fin 3)).ι
    (leftJoinExtensionsRestrict (SSet.boundary 1).ι
      (SSet.yonedaEquiv.symm SSet.coherentIso.hom.{0}.edge)) :=
  rightFibrations_leftJoinExtensionsRestrict_boundary 1 _ _
    (rightHornInclusions.intro 2 (by decide))

end LeanFormalizations.Quasicategories
