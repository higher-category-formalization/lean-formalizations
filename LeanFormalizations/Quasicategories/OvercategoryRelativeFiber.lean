module

public import LeanFormalizations.Quasicategories.JoinExtensions
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit
public import LeanFormalizations.Quasicategories.RelativeSliceOpposite
public import LeanFormalizations.Quasicategories.OvercategoryRelativeRightFibration
public import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Strict fibers of relative overcategory projections

The actual relative projection over an inner fibration is a right
fibration. This is relative overcategory restriction along the inclusion
of the empty diagram, whose overcategory projection is an isomorphism.

The strict slice fiber maps by a right fibration to the corresponding
ambient pullback fiber. A Kan complex on the ambient side therefore gives
a Kan complex on the slice side. This supplies the strict fiber used in
HTT Proposition 2.4.2.4.
-/

public section

open CategoryTheory Limits Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- Projection from the overcategory of the empty diagram identifies it
with the original simplicial set. -/
theorem isIso_leftJoinExtensionsProjection_initial (X : SSet.{u}) :
    IsIso (leftJoinExtensionsProjection (initial.to X)) := by
  let appIso (d : SimplexCategoryᵒᵖ) :
      IsIso ((leftJoinExtensionsProjection (initial.to X)).app d) := by
    apply (CategoryTheory.isIso_iff_bijective _).2
    let T := (SSet.stdSimplex.{u}).obj d.unop
    let e := @asIso _ _ _ _ (simplicialJoinInl T (⊥_ SSet.{u})) (isIso_simplicialJoinInl_initial T)
    constructor
    · intro a b hab
      apply Under.UnderMorphism.ext
      apply (cancel_epi e.hom).1
      exact SSet.yonedaEquiv.injective hab
    · intro x
      let k := e.inv ≫ SSet.yonedaEquiv.symm x
      refine ⟨(leftJoinExtensionsSimplexEquiv (initial.to X) d.unop).symm
        ⟨k, initialIsInitial.hom_ext _ _⟩, ?_⟩
      change SSet.yonedaEquiv (e.hom ≫ e.inv ≫ SSet.yonedaEquiv.symm x) = x
      rw [e.hom_inv_id_assoc, Equiv.apply_symm_apply]
  exact NatIso.isIso_of_isIso_app _

/-- The actual comparison from an overcategory into the pulled-back
overcategory of the image diagram. -/
noncomputable def leftJoinExtensionsRelativeProjection {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensions p ⟶ pullback q (leftJoinExtensionsProjection (p ≫ q)) :=
  pullback.lift (leftJoinExtensionsProjection p) (leftJoinExtensionsPostcomp p q)
    (leftJoinExtensionsPostcomp_projection p q).symm

/-- The first projection of the relative comparison is the overcategory projection. -/
theorem leftJoinExtensionsRelativeProjection_fst {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensionsRelativeProjection p q ≫ pullback.fst q (leftJoinExtensionsProjection (p ≫ q)) =
      leftJoinExtensionsProjection p :=
  pullback.lift_fst _ _ _

/-- The second projection of the relative comparison is postcomposition. -/
theorem leftJoinExtensionsRelativeProjection_snd {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensionsRelativeProjection p q ≫ pullback.snd q (leftJoinExtensionsProjection (p ≫ q)) =
      leftJoinExtensionsPostcomp p q :=
  pullback.lift_snd _ _ _

/-- Over an inner fibration, the comparison to the pulled-back overcategory
of the image diagram is a right fibration. -/
theorem rightFibrations_leftJoinExtensionsRelativeProjection {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q] :
    rightFibrations (leftJoinExtensionsRelativeProjection p q) := by
  let k : (⊥_ SSet.{u}) ⟶ K := initial.to _
  let : Mono k := by
    apply (NatTrans.mono_iff_mono_app k).2
    intro d
    apply (CategoryTheory.mono_iff_injective _).2
    have ini : IsInitial ((⊥_ SSet.{u}).obj d) :=
      IsInitial.isInitialObj ((evaluation _ (Type u)).obj d) _ initialIsInitial
    have empty := (Types.initial_iff_empty _).1 ⟨ini⟩
    exact fun x _ _ ↦ (empty.false x).elim
  let r := leftJoinExtensionsRelativeComparison k p q
  let a := leftJoinExtensionsPostcomp (k ≫ p) q ≫ (leftJoinExtensionsAssocIso k p q).hom
  let b := leftJoinExtensionsRestrict k (p ≫ q)
  let aProjection := leftJoinExtensionsProjection (k ≫ p)
  let bProjection := leftJoinExtensionsProjection (k ≫ p ≫ q)
  have aIso : IsIso aProjection := by
    change IsIso (leftJoinExtensionsProjection (k ≫ p))
    rw [initialIsInitial.hom_ext (k ≫ p) (initial.to X)]
    exact isIso_leftJoinExtensionsProjection_initial X
  have bIso : IsIso bProjection := by
    change IsIso (leftJoinExtensionsProjection (k ≫ p ≫ q))
    rw [initialIsInitial.hom_ext (k ≫ p ≫ q) (initial.to Y)]
    exact isIso_leftJoinExtensionsProjection_initial Y
  have ha : aProjection ≫ q = a ≫ bProjection := by
    dsimp only [a, aProjection, bProjection]
    rw [Category.assoc, leftJoinExtensionsAssocIso_hom_eqToHom,
      leftJoinExtensions_transport_projection, leftJoinExtensionsPostcomp_projection]
    exact Category.assoc k p q
  have hb : leftJoinExtensionsProjection (p ≫ q) = b ≫ bProjection :=
    (leftJoinExtensionsRestrict_projection k (p ≫ q)).symm
  let s : IsPullback (pullback.fst a b ≫ aProjection) (pullback.snd a b)
      q (leftJoinExtensionsProjection (p ≫ q)) :=
    (IsPullback.of_hasPullback a b).of_iso (Iso.refl _) (asIso aProjection)
      (Iso.refl _) (asIso bProjection) (Category.id_comp _).symm
      (by simp) ha (by simpa only [Iso.refl_hom, Category.id_comp, asIso_hom] using hb.symm)
  have h : r ≫ s.isoPullback.hom = leftJoinExtensionsRelativeProjection p q := by
    apply pullback.hom_ext
    · rw [Category.assoc, s.isoPullback_hom_fst, ← Category.assoc]
      change leftJoinExtensionsRelativeComparison k p q ≫ pullback.fst a b ≫ aProjection =
        leftJoinExtensionsRelativeProjection p q ≫ pullback.fst q (leftJoinExtensionsProjection (p ≫ q))
      rw [← Category.assoc, leftJoinExtensionsRelativeComparison_fst, leftJoinExtensionsRestrict_projection]
      exact (leftJoinExtensionsRelativeProjection_fst p q).symm
    · rw [Category.assoc, s.isoPullback_hom_snd]
      exact (leftJoinExtensionsRelativeComparison_snd k p q).trans
        (leftJoinExtensionsRelativeProjection_snd p q).symm
  let e : Arrow.mk r ≅ Arrow.mk (leftJoinExtensionsRelativeProjection p q) :=
    Arrow.isoMk (Iso.refl _) s.isoPullback (by
      change (𝟙 _) ≫ leftJoinExtensionsRelativeProjection p q = r ≫ s.isoPullback.hom
      rw [Category.id_comp, h])
  exact (rightFibrations.arrow_mk_iso_iff e).1 (rightFibrations_leftJoinExtensionsRelativeComparison k p q)

/-- A parameter in the overcategory of the image diagram yields an actual
map from the pulled-back overcategory to the corresponding fiber of the ambient map. -/
noncomputable def leftJoinExtensionsRelativeFiberProjection {K T X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (s : T ⟶ leftJoinExtensions (p ≫ q)) :
    pullback (leftJoinExtensionsPostcomp p q) s ⟶
      pullback q (s ≫ leftJoinExtensionsProjection (p ≫ q)) :=
  pullback.lift (pullback.fst _ _ ≫ leftJoinExtensionsProjection p) (pullback.snd _ _) (by
    rw [Category.assoc, ← leftJoinExtensionsPostcomp_projection, ← Category.assoc,
      pullback.condition, Category.assoc])

/-- The fiber comparison sends an extension to its underlying simplex. -/
theorem leftJoinExtensionsRelativeFiberProjection_fst {K T X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (s : T ⟶ leftJoinExtensions (p ≫ q)) :
    leftJoinExtensionsRelativeFiberProjection p q s ≫
        pullback.fst q (s ≫ leftJoinExtensionsProjection (p ≫ q)) =
      pullback.fst (leftJoinExtensionsPostcomp p q) s ≫ leftJoinExtensionsProjection p :=
  pullback.lift_fst _ _ _

/-- The fiber comparison fixes the parameter. -/
theorem leftJoinExtensionsRelativeFiberProjection_snd {K T X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (s : T ⟶ leftJoinExtensions (p ≫ q)) :
    leftJoinExtensionsRelativeFiberProjection p q s ≫
        pullback.snd q (s ≫ leftJoinExtensionsProjection (p ≫ q)) =
      pullback.snd (leftJoinExtensionsPostcomp p q) s :=
  pullback.lift_snd _ _ _

/-- The parameterwise comparison of actual fibers is obtained by base-changing
the relative overcategory projection. -/
theorem isPullback_leftJoinExtensionsRelativeFiberProjection {K T X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (s : T ⟶ leftJoinExtensions (p ≫ q)) :
    ∃ j : pullback q (s ≫ leftJoinExtensionsProjection (p ≫ q)) ⟶
        pullback q (leftJoinExtensionsProjection (p ≫ q)),
      j ≫ pullback.fst q (leftJoinExtensionsProjection (p ≫ q)) =
        pullback.fst q (s ≫ leftJoinExtensionsProjection (p ≫ q)) ∧
      j ≫ pullback.snd q (leftJoinExtensionsProjection (p ≫ q)) =
        pullback.snd q (s ≫ leftJoinExtensionsProjection (p ≫ q)) ≫ s ∧
      IsPullback (pullback.fst (leftJoinExtensionsPostcomp p q) s)
        (leftJoinExtensionsRelativeFiberProjection p q s)
        (leftJoinExtensionsRelativeProjection p q) j := by
  let r := leftJoinExtensionsProjection (p ≫ q)
  let f := leftJoinExtensionsPostcomp p q
  let u := leftJoinExtensionsRelativeFiberProjection p q s
  let v := leftJoinExtensionsRelativeProjection p q
  let j : pullback q (s ≫ r) ⟶ pullback q r :=
    pullback.lift (pullback.fst q (s ≫ r)) (pullback.snd q (s ≫ r) ≫ s) (by
      rw [pullback.condition, Category.assoc])
  have j₁ : j ≫ pullback.fst q r = pullback.fst q (s ≫ r) := pullback.lift_fst _ _ _
  have j₂ : j ≫ pullback.snd q r = pullback.snd q (s ≫ r) ≫ s := pullback.lift_snd _ _ _
  have u₁ : u ≫ pullback.fst q (s ≫ r) = pullback.fst f s ≫ leftJoinExtensionsProjection p :=
    leftJoinExtensionsRelativeFiberProjection_fst p q s
  have u₂ : u ≫ pullback.snd q (s ≫ r) = pullback.snd f s := pullback.lift_snd _ _ _
  have v₁ : v ≫ pullback.fst q r = leftJoinExtensionsProjection p :=
    leftJoinExtensionsRelativeProjection_fst p q
  have v₂ : v ≫ pullback.snd q r = f :=
    leftJoinExtensionsRelativeProjection_snd p q
  have hbot : IsPullback j (pullback.snd q (s ≫ r)) (pullback.snd q r) s := by
    apply IsPullback.of_right _ j₂ (IsPullback.of_hasPullback q r)
    rw [j₁]
    exact IsPullback.of_hasPullback q (s ≫ r)
  have houter : IsPullback (pullback.fst f s) (u ≫ pullback.snd q (s ≫ r))
      (v ≫ pullback.snd q r) s := by
    rw [u₂, v₂]
    exact IsPullback.of_hasPullback f s
  refine ⟨j, j₁, j₂, houter.of_bot ?_ hbot⟩
  apply pullback.hom_ext
  · change (pullback.fst f s ≫ v) ≫ pullback.fst q r = (u ≫ j) ≫ pullback.fst q r
    rw [Category.assoc, v₁, Category.assoc, j₁, u₁]
  · change (pullback.fst f s ≫ v) ≫ pullback.snd q r = (u ≫ j) ≫ pullback.snd q r
    rw [Category.assoc, v₂, Category.assoc, j₂, ← Category.assoc u, u₂, pullback.condition]

/-- The strict fiber of the overcategory comparison is a right fibration
over the associated pullback fiber of the ambient map. -/
theorem rightFibrations_leftJoinExtensionsRelativeFiberProjection {K T X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q]
    (s : T ⟶ leftJoinExtensions (p ≫ q)) :
    rightFibrations (leftJoinExtensionsRelativeFiberProjection p q s) := by
  obtain ⟨j, _, _, pb⟩ := isPullback_leftJoinExtensionsRelativeFiberProjection p q s
  exact rightFibrations.of_isPullback pb (rightFibrations_leftJoinExtensionsRelativeProjection p q)

/-- A Kan pullback fiber of the ambient map supplies a Kan pullback fiber of
its overcategory comparison at the corresponding parameter. -/
theorem kanComplex_leftJoinExtensionsRelativeFiber {K T X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q]
    (s : T ⟶ leftJoinExtensions (p ≫ q))
    [SSet.KanComplex (pullback q (s ≫ leftJoinExtensionsProjection (p ≫ q)))] :
    SSet.KanComplex (pullback (leftJoinExtensionsPostcomp p q) s) := by
  let f := leftJoinExtensionsRelativeFiberProjection p q s
  let : Fibration f := fibration_of_rightFibrations_of_kanComplex _
    (rightFibrations_leftJoinExtensionsRelativeFiberProjection p q s)
  exact isFibrant_of_fibration f

end LeanFormalizations.Quasicategories
