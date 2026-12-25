module

public import LeanFormalizations.Quasicategories.PresheafSlicePullback
public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import Mathlib.AlgebraicTopology.ModelCategory.Instances
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Extension of trivial fibrations along monomorphisms

Cisinski, Lemma 5.1.20 (30 July 2026, printed p. 193).
The actual right adjoint to slice pullback gives an extension with the
specified pullback square. The generic statement uses only lifting against
all monomorphisms. Specialization to presheaves with mono cofibrations
uses the original trivial fibration class of the weak factorization system.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u w

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- In an adjoint triple, full faithfulness of the left adjoint makes the
counit of the right adjunction invertible. Use actual hom-set adjunctions
so this needs no additional construction of an adjoint triple. -/
private theorem counit_app_isIso_of_fullyFaithful_left
    {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {Q : D ⥤ C} {R : C ⥤ D}
    (left : L ⊣ Q) (right : Q ⊣ R) [L.Full] [L.Faithful] (P : C) :
    IsIso (right.counit.app P) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e : (T ⟶ Q.obj (R.obj P)) ≃ (T ⟶ P) :=
    ((left.homEquiv T (R.obj P)).symm.trans (right.homEquiv (L.obj T) P).symm).trans
      (Iso.homCongr (asIso (left.unit.app T)).symm (Iso.refl P))
  have he : (fun f : T ⟶ Q.obj (R.obj P) ↦ f ≫ right.counit.app P) =
      (e : (T ⟶ Q.obj (R.obj P)) → (T ⟶ P)) := by
    funext f
    change f ≫ right.counit.app P = left.unit.app T ≫
      ((right.homEquiv (L.obj T) P).symm ((left.homEquiv T (R.obj P)).symm f) ≫ 𝟙 P)
    have hunit : left.unit.app T ≫ Q.map ((left.homEquiv T (R.obj P)).symm f) = f := by
      change (left.homEquiv T (R.obj P)) ((left.homEquiv T (R.obj P)).symm f) = f
      exact Equiv.apply_symm_apply _ _
    rw [Category.comp_id, right.homEquiv_counit, ← Category.assoc, hunit]
  constructor
  · intro f g hfg
    apply e.injective
    exact (congrFun he f).symm.trans (hfg.trans (congrFun he g))
  · intro k
    obtain ⟨f, hf⟩ := e.surjective k
    exact ⟨f, (congrFun he f).trans hf⟩

variable {C : Type u} [Category.{w} C] [HasPullbacks C]

/-- Postcomposition in the slice along a mono is fully faithful, with the
same underlying arrow. -/
private def overMapFullyFaithfulOfMono {Y Y' : C} (v : Y ⟶ Y') [Mono v] :
    (Over.map v).FullyFaithful where
  preimage {A B} f := Over.homMk f.left (by
    apply (cancel_mono v).1
    simpa only [Category.assoc, Over.map_obj_hom] using Over.w f)
  map_preimage _ := Over.OverMorphism.ext rfl
  preimage_map _ := Over.OverMorphism.ext rfl

/-- The actual slice pullback preserves the underlying monomorphism. -/
private theorem mono_left_overPullback_map {Y Y' : C} (v : Y ⟶ Y')
    {A B : Over Y'} (m : A ⟶ B) [Mono m.left] :
    Mono ((Over.pullback v).map m).left := by
  constructor
  intro T f g h
  apply pullback.hom_ext
  · apply (cancel_mono m.left).1
    simpa only [Category.assoc, Over.pullback_map_left, pullback.lift_fst] using
      congrArg (fun k ↦ k ≫ pullback.fst B.hom v) h
  · simpa only [Category.assoc, Over.pullback_map_left, pullback.lift_snd] using
      congrArg (fun k ↦ k ≫ pullback.snd B.hom v) h

/-- Extend a map lifting against every mono along a mono, with its specified
Cartesian square. -/
theorem exists_rlp_monomorphisms_extension_of_mono {X Y Y' : C}
    (p : X ⟶ Y) (v : Y ⟶ Y') [Mono v]
    (hv : (Over.pullback v).IsLeftAdjoint) (hp : (monomorphisms C).rlp p) :
    ∃ (X' : C) (u : X ⟶ X') (p' : X' ⟶ Y'),
      (monomorphisms C).rlp p' ∧ IsPullback u p p' v := by
  let Q := Over.pullback v
  let : Q.IsLeftAdjoint := hv
  let L := Over.map v
  let R := Q.rightAdjoint
  let adj : Q ⊣ R := Adjunction.ofIsLeftAdjoint Q
  let ff := overMapFullyFaithfulOfMono v
  let : L.Full := ff.full
  let : L.Faithful := ff.faithful
  let P := Over.mk p
  let : IsIso (adj.counit.app P) :=
    counit_app_isIso_of_fullyFaithful_left (Over.mapPullbackAdj v) adj P
  let P' := R.obj P
  let p' := P'.hom
  have hp' : (monomorphisms C).rlp p' := by
    intro A B j hj
    let : Mono j := hj
    constructor
    intro a b sq
    let k : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
    let aOver : Over.mk (j ≫ b) ⟶ P' := Over.homMk a sq.w
    let a0 := (adj.homEquiv _ P).symm aOver
    let : Mono (Q.map k).left := mono_left_overPullback_map v k
    have sq0 : CommSq a0.left (Q.map k).left p (Q.obj (Over.mk b)).hom :=
      ⟨(Over.w a0).trans (Over.w (Q.map k)).symm⟩
    obtain ⟨l⟩ := ((hp (Q.map k).left (show Mono (Q.map k).left from inferInstance)).sq_hasLift sq0).exists_lift
    let l0 : Q.obj (Over.mk b) ⟶ P := Over.homMk l.l l.fac_right
    let d := (adj.homEquiv _ P) l0
    have hd : k ≫ d = aOver := by
      change k ≫ (adj.homEquiv _ P) l0 = aOver
      rw [← adj.homEquiv_naturality_left, ← Equiv.eq_symm_apply]
      exact Over.OverMorphism.ext l.fac_left
    exact CommSq.HasLift.mk' ⟨d.left, congrArg Over.Hom.left hd, Over.w d⟩
  let e := asIso (adj.counit.app P)
  let eC : X ≅ pullback p' v := (Over.forget Y).mapIso e.symm
  let u := eC.hom ≫ pullback.fst p' v
  have hP : eC.hom ≫ pullback.snd p' v = p := Over.w e.inv
  have sq : CommSq u p p' v := ⟨by
    dsimp only [u]
    rw [Category.assoc, pullback.condition, ← Category.assoc, hP]⟩
  exact ⟨P'.left, u, p', hp', IsPullback.of_iso_pullback sq eC rfl hP⟩

/-- The actual weak factorization system, with all monos as cofibrations,
turns the preceding lifting statement into the trivial-fibration statement. -/
theorem exists_trivialFibrations_extension_of_mono
    [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] [CategoryWithCofibrations C]
    [IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C)]
    (hC : cofibrations C = monomorphisms C) {X Y Y' : C}
    (p : X ⟶ Y) (v : Y ⟶ Y') [Mono v]
    (hv : (Over.pullback v).IsLeftAdjoint) (hp : trivialFibrations C p) :
    ∃ (X' : C) (u : X ⟶ X') (p' : X' ⟶ Y'),
      trivialFibrations C p' ∧ IsPullback u p p' v := by
  have he : (monomorphisms C).rlp = trivialFibrations C := by
    rw [← hC, cofibrations_rlp]
  obtain ⟨X', u, p', hp', hc⟩ := exists_rlp_monomorphisms_extension_of_mono p v hv (by
    rw [he]; exact hp)
  exact ⟨X', u, p', by rwa [he] at hp', hc⟩

/-- Cisinski Lemma 5.1.20, for presheaves on a small category (in particular
an Eilenberg–Zilber category) with mono cofibrations. Only the first
weak factorization system of the model structure is used. -/
theorem exists_presheaf_trivialFibrations_extension_of_mono
    {I : Type u} [SmallCategory I]
    [CategoryWithWeakEquivalences (Iᵒᵖ ⥤ Type u)]
    [CategoryWithFibrations (Iᵒᵖ ⥤ Type u)]
    [CategoryWithCofibrations (Iᵒᵖ ⥤ Type u)]
    [IsWeakFactorizationSystem (cofibrations (Iᵒᵖ ⥤ Type u)) (trivialFibrations (Iᵒᵖ ⥤ Type u))]
    (hC : cofibrations (Iᵒᵖ ⥤ Type u) = monomorphisms (Iᵒᵖ ⥤ Type u))
    {X Y Y' : Iᵒᵖ ⥤ Type u} (p : X ⟶ Y) (v : Y ⟶ Y') [Mono v]
    (hp : trivialFibrations (Iᵒᵖ ⥤ Type u) p) :
    ∃ (X' : Iᵒᵖ ⥤ Type u) (u : X ⟶ X') (p' : X' ⟶ Y'),
      trivialFibrations (Iᵒᵖ ⥤ Type u) p' ∧ IsPullback u p p' v :=
  exists_trivialFibrations_extension_of_mono hC p v (presheafSlicePullback_isLeftAdjoint v) hp

/-- The simplicial version in every universe, keeping the original monos and
pullback maps. -/
theorem exists_simplicial_rlp_extension_of_mono
    {X Y Y' : SSet.{u}} (p : X ⟶ Y) (v : Y ⟶ Y') [Mono v]
    (hp : (monomorphisms SSet.{u}).rlp p) :
    ∃ (X' : SSet.{u}) (u : X ⟶ X') (p' : X' ⟶ Y'),
      (monomorphisms SSet.{u}).rlp p' ∧ IsPullback u p p' v :=
  exists_rlp_monomorphisms_extension_of_mono p v (simplicialSlicePullback_isLeftAdjoint v) hp

end

end LeanFormalizations.Quasicategories
