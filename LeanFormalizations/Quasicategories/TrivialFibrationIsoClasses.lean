module

public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Trivial fibrations and isomorphism classes

The right lifting property against monomorphisms gives a section and connects
vertices over the same point by coherent isomorphisms. This supplies the
isomorphism-classes comparison used in Cisinski's account of categorical equivalences.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

universe u

namespace SSet

noncomputable section

private abbrev twoPoints : SSet.{u} :=
  (Functor.const _).obj (ULift.{u} Bool)

private def pairOfVertices {X : SSet.{u}} (x y : X _⦋0⦌) : twoPoints ⟶ X where
  app d := ↾fun b ↦ if b.down then (SSet.const (X := twoPoints) y).app d b
    else (SSet.const (X := twoPoints) x).app d b
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b⟩
    cases b
    · exact ConcreteCategory.congr_hom ((SSet.const (X := twoPoints) x).naturality f) ⟨false⟩
    · exact ConcreteCategory.congr_hom ((SSet.const (X := twoPoints) y).naturality f) ⟨true⟩

private theorem pairOfVertices_zero {X : SSet.{u}} (x y : X _⦋0⦌) (b : Bool) :
    (pairOfVertices x y).app (op ⦋0⦌) (ULift.up b) = if b then y else x := by
  cases b <;> simp [pairOfVertices, SSet.const]

private abbrev coherentEndpoints : twoPoints.{u} ⟶ coherentIso.{u} :=
  pairOfVertices coherentIso.x₀ coherentIso.x₁

private theorem coherentEndpoints_mono : Mono coherentEndpoints.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  rw [mono_iff_injective]
  have hzero : Function.Injective (coherentEndpoints.{u}.app (op ⦋0⦌)) := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases a <;> cases b
    · rfl
    · have h' : coherentIso.x₀.{u} = coherentIso.x₁ := by
        simpa [coherentEndpoints, pairOfVertices, SSet.const] using h
      exact False.elim (Bool.false_ne_true
        (congr_arg (fun z : coherentIso _⦋0⦌ ↦ WalkingIso.equivBool (z.obj 0)) h'))
    · have h' : coherentIso.x₁.{u} = coherentIso.x₀ := by
        simpa [coherentEndpoints, pairOfVertices, SSet.const] using h
      exact False.elim (Bool.false_ne_true
        (congr_arg (fun z : coherentIso _⦋0⦌ ↦ WalkingIso.equivBool (z.obj 0)) h'.symm))
    · rfl
  intro a b hab
  let v : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  apply hzero
  exact (ConcreteCategory.congr_hom (coherentEndpoints.naturality v) a).trans
    ((congr_arg (coherentIso.map v) hab).trans
      (ConcreteCategory.congr_hom (coherentEndpoints.naturality v) b).symm)

private theorem isIsomorphic_of_same_image {X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p)
    {x y : X _⦋0⦌} (hxy : p.app _ x = p.app _ y) :
    IsIsomorphic (HomotopyCategory.mk x) (HomotopyCategory.mk y) := by
  have sq : CommSq (pairOfVertices x y) coherentEndpoints p (SSet.const (p.app _ x)) := by
    constructor
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨b⟩
    cases b
    · exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
        (congr_app (SSet.const_comp (X := twoPoints) x p) d) (ULift.up false)
    · have h := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
        (congr_app (SSet.const_comp (X := twoPoints) y p) d) (ULift.up true)
      rw [← hxy] at h
      exact h
  have := hp _ coherentEndpoints_mono
  let g := sq.lift
  have hx : g.app _ coherentIso.x₀ = x := by
    have h := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (congr_app sq.fac_left (op ⦋0⦌)) (ULift.up false : ULift.{u} Bool)
    change g.app _ ((pairOfVertices coherentIso.x₀ coherentIso.x₁).app (op ⦋0⦌) (ULift.up false)) =
      (pairOfVertices x y).app (op ⦋0⦌) (ULift.up false) at h
    exact (congr_arg (fun z ↦ g.app _ z)
      (pairOfVertices_zero coherentIso.x₀ coherentIso.x₁ false).symm).trans
      (h.trans (pairOfVertices_zero x y false))
  have hy : g.app _ coherentIso.x₁ = y := by
    have h := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (congr_app sq.fac_left (op ⦋0⦌)) (ULift.up true : ULift.{u} Bool)
    change g.app _ ((pairOfVertices coherentIso.x₀ coherentIso.x₁).app (op ⦋0⦌) (ULift.up true)) =
      (pairOfVertices x y).app (op ⦋0⦌) (ULift.up true) at h
    exact (congr_arg (fun z ↦ g.app _ z)
      (pairOfVertices_zero coherentIso.x₀ coherentIso.x₁ true).symm).trans
      (h.trans (pairOfVertices_zero x y true))
  rw [← hx, ← hy]
  let h := coherentIso.invStructHom.map g
  refine ⟨⟨HomotopyCategory.homMk (coherentIso.hom.map g), HomotopyCategory.homMk h.inv, ?_, ?_⟩⟩
  · simpa using HomotopyCategory.homMk_comp_homMk h.homInvId
  · simpa using HomotopyCategory.homMk_comp_homMk h.invHomId

/-- Right lifting against monomorphisms implies bijectivity on isomorphism classes
of the homotopy categories. -/
theorem bijective_hoIsoClasses_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map p) := by
  let A : Y.Subcomplex := ⊥
  have sq : CommSq (Subcomplex.isInitialBot.to X) A.ι p (𝟙 Y) :=
    ⟨Subsingleton.elim _ _⟩
  have := hp A.ι (monomorphisms.infer_property A.ι)
  let s := sq.lift
  have hs : s ≫ p = 𝟙 Y := sq.fac_right
  let F := hoFunctor ⋙ isomorphismClasses
  have hright : Function.RightInverse (F.map s) (F.map p) := by
    intro y
    have h := congr_arg (fun f ↦ F.map f) hs
    rw [F.map_comp, F.map_id] at h
    exact ConcreteCategory.congr_hom h y
  have hleft : Function.LeftInverse (F.map s) (F.map p) := by
    intro o
    refine Quotient.inductionOn o ?_
    intro a
    induction a using HomotopyCategory.rec with
    | mk x =>
      apply Quotient.sound
      exact isIsomorphic_of_same_image hp
        (ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) (p.app _ x))
  exact ⟨hleft.injective, hright.surjective⟩

open MonoidalClosed in
example : Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map
    ((pre (horn.{0} 2 1).ι).app (nerve (Fin 2)))) :=
  bijective_hoIsoClasses_of_rlp_monomorphisms
    ((innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).rlp_pre)

end

end SSet
