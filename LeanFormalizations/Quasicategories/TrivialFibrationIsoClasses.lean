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
open CartesianMonoidalCategory (fst lift)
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

private theorem exists_section_of_rlp_mono {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) : ∃ s : Y ⟶ X, s ≫ p = 𝟙 Y := by
  let A : Y.Subcomplex := ⊥
  have sq : CommSq (Subcomplex.isInitialBot.to X) A.ι p (𝟙 Y) :=
    ⟨Subsingleton.elim _ _⟩
  have := hp A.ι (monomorphisms.infer_property A.ι)
  exact ⟨sq.lift, sq.fac_right⟩

open MonoidalCategory in
/-- Two lifts of the same map into the base of a trivial Kan fibration are
coherently homotopic over that map. -/
theorem exists_coherentHomotopy_over_of_rlp_monomorphisms {A X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : (monomorphisms SSet.{u}).rlp p) {f g : A ⟶ X} {b : A ⟶ Y}
    (hf : f ≫ p = b) (hg : g ≫ p = b) :
    ∃ H : A ⊗ coherentIso.{u} ⟶ X,
      lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = f ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = g ∧
      H ≫ p = fst A coherentIso ≫ b := by
  let i := A ◁ coherentEndpoints
  have : Mono i := by
    apply (NatTrans.mono_iff_mono_app i).2
    intro d
    apply (mono_iff_injective _).2
    intro a b h
    let _ : Mono coherentEndpoints.{u} := coherentEndpoints_mono
    change (a.1, coherentEndpoints.app d a.2) = (b.1, coherentEndpoints.app d b.2) at h
    have h₁ := congrArg (Prod.fst : A.obj d × coherentIso.obj d → A.obj d) h
    have h₂ := congrArg (Prod.snd : A.obj d × coherentIso.obj d → coherentIso.obj d) h
    exact Prod.ext h₁ ((mono_iff_injective (coherentEndpoints.app d)).1 inferInstance h₂)
  let boundary : A ⊗ twoPoints ⟶ X :=
    { app d := ↾fun ab ↦ if ab.2.down then g.app d ab.1 else f.app d ab.1
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, ⟨b⟩⟩
        cases b
        · exact ConcreteCategory.congr_hom (f.naturality φ) a
        · exact ConcreteCategory.congr_hom (g.naturality φ) a }
  have sq : CommSq boundary i p (fst A coherentIso ≫ b) := by
    constructor
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, ⟨b⟩⟩
    cases b
    · exact ConcreteCategory.congr_hom (congr_app hf d) a
    · exact ConcreteCategory.congr_hom (congr_app hg d) a
  have := hp i (show Mono i from inferInstance)
  let endpoint (b : Bool) : A ⟶ A ⊗ twoPoints :=
    lift (𝟙 A) { app _ := ↾fun _ ↦ ULift.up b }
  have endpoint_comp (b : Bool) :
      endpoint b ≫ i = lift (𝟙 A) (SSet.const (if b then coherentIso.x₁ else coherentIso.x₀)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [endpoint, i]
    · simp only [Category.assoc, i, CartesianMonoidalCategory.whiskerLeft_snd,
        CartesianMonoidalCategory.lift_snd]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro x
      cases b <;> rfl
  have fac (b : Bool) : lift (𝟙 A) (SSet.const (if b then coherentIso.x₁ else coherentIso.x₀)) ≫
      sq.lift = (if b then g else f) := by
    rw [← endpoint_comp, Category.assoc, sq.fac_left]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    cases b <;> rfl
  exact ⟨sq.lift, fac false, fac true, sq.fac_right⟩

open MonoidalCategory in
/-- A map lifting against the monomorphisms has a section and a coherent homotopy
from the composite with that section to the identity, over the base. -/
theorem exists_coherentSection_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) :
    ∃ (s : Y ⟶ X) (H : X ⊗ coherentIso.{u} ⟶ X),
      s ≫ p = 𝟙 Y ∧
      lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ H = p ≫ s ∧
      lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ H = 𝟙 X ∧
      H ≫ p = fst X coherentIso ≫ p := by
  obtain ⟨s, hs⟩ := exists_section_of_rlp_mono hp
  obtain ⟨H, h₀, h₁, hbase⟩ :=
    exists_coherentHomotopy_over_of_rlp_monomorphisms hp (by rw [Category.assoc, hs, Category.comp_id])
      (Category.id_comp p)
  exact ⟨s, H, hs, h₀, h₁, hbase⟩

/-- Right lifting against monomorphisms implies bijectivity on isomorphism classes
of the homotopy categories. -/
theorem bijective_hoIsoClasses_of_rlp_monomorphisms {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : (monomorphisms SSet.{u}).rlp p) :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map p) := by
  obtain ⟨s, hs⟩ := exists_section_of_rlp_mono hp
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
