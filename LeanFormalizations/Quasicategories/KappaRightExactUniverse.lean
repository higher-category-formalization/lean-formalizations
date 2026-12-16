module

public import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
public import LeanFormalizations.Quasicategories.KappaRightExactPointTest

import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Universe transfer for κ-right exactness

The point overcategory of a lifted vertex is the lift of the original point
overcategory, over the lifted target. This compares the point tests in
[HTT Proposition 5.3.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=408).
Applying the converse in the larger universe
then allows every right-fibration test there.
-/

public section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories

noncomputable section

private def uliftStdJoinIso (d : SimplexCategory) (K : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj (simplicialJoin (SSet.stdSimplex.obj d) K) ≅
      simplicialJoin (SSet.stdSimplex.obj d) ((SSet.uliftFunctor.{v, u}).obj K) :=
  uliftJoinIso _ _ ≪≫ simplicialJoinBifunctor.mapIso ((uliftStdIso d).prod (Iso.refl _))

private theorem uliftStdJoinIso_inr (d : SimplexCategory) (K : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).map (simplicialJoinInr (SSet.stdSimplex.obj d) K) ≫
      (uliftStdJoinIso.{u, v} d K).hom =
        simplicialJoinInr (SSet.stdSimplex.obj d) ((SSet.uliftFunctor.{v, u}).obj K) := by
  rw [uliftStdJoinIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inr]
  exact (simplicialJoinInr_naturality (uliftStdIso d).hom (𝟙 _)).trans (Category.id_comp _)

private theorem uliftStdJoinIso_inl (d : SimplexCategory) (K : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).map (simplicialJoinInl (SSet.stdSimplex.obj d) K) ≫
      (uliftStdJoinIso.{u, v} d K).hom =
        (uliftStdIso d).hom ≫
          simplicialJoinInl (SSet.stdSimplex.obj d) ((SSet.uliftFunctor.{v, u}).obj K) := by
  rw [uliftStdJoinIso, Iso.trans_hom, ← Category.assoc, uliftJoinIso_inl]
  exact simplicialJoinInl_naturality (uliftStdIso d).hom (𝟙 _)

private theorem uliftStdJoinIso_naturality (K : SSet.{u}) {d e : SimplexCategory} (f : d ⟶ e) :
    (SSet.uliftFunctor.{v, u}).map (simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 K)) ≫
      (uliftStdJoinIso.{u, v} e K).hom =
    (uliftStdJoinIso.{u, v} d K).hom ≫
      simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 ((SSet.uliftFunctor.{v, u}).obj K)) := by
  simp only [uliftStdJoinIso, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, uliftJoinIso_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  rfl

private def uliftLeftJoinExtensionsEquiv {K X : SSet.{u}} (p : K ⟶ X) (d : SimplexCategory) :
    ((SSet.uliftFunctor.{v, u}).obj (leftJoinExtensions p)).obj (op d) ≃
      (leftJoinExtensions ((SSet.uliftFunctor.{v, u}).map p)).obj (op d) := by
  let F := SSet.uliftFunctor.{v, u}
  let ff := fullyFaithfulSSetULift.{u, v}
  let i := uliftStdJoinIso.{u, v} d K
  refine Equiv.ulift.trans ((leftJoinExtensionsSimplexEquiv p d).trans
    ((Equiv.subtypeEquiv (ff.homEquiv.trans (i.homCongr (Iso.refl _))) ?_).trans
      (leftJoinExtensionsSimplexEquiv (F.map p) d).symm))
  intro g
  change simplicialJoinInr _ K ≫ g = p ↔
    simplicialJoinInr _ (F.obj K) ≫ i.inv ≫ F.map g ≫ 𝟙 _ = F.map p
  rw [Category.comp_id, ← uliftStdJoinIso_inr, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp]
  exact ⟨congrArg F.map, ff.map_injective⟩

/-- Changing the universe of a diagram commutes with forming its overcategory,
where the fixed diagram lies on the right of the join. -/
def uliftLeftJoinExtensionsIso {K X : SSet.{u}} (p : K ⟶ X) :
    (SSet.uliftFunctor.{v, u}).obj (leftJoinExtensions p) ≅
      leftJoinExtensions ((SSet.uliftFunctor.{v, u}).map p) := by
  refine NatIso.ofComponents (fun d ↦ (uliftLeftJoinExtensionsEquiv p d.unop).toIso) ?_
  intro d e f
  let F := SSet.uliftFunctor.{v, u}
  let a := uliftStdJoinIso.{u, v} e.unop K
  let b := uliftStdJoinIso.{u, v} d.unop K
  let k := simplicialJoinBifunctor.map (SSet.stdSimplex.map f.unop ×ₘ 𝟙 K)
  let k' := simplicialJoinBifunctor.map (SSet.stdSimplex.map f.unop ×ₘ 𝟙 (F.obj K))
  have h : a.inv ≫ F.map k = k' ≫ b.inv := by
    apply (cancel_mono b.hom).mp
    rw [Category.assoc, uliftStdJoinIso_naturality, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply ConcreteCategory.hom_ext
  intro x
  apply Under.UnderMorphism.ext
  exact congrArg (fun t ↦ t ≫ F.map x.down.right) h

/-- The comparison commutes with the projections that restrict to the free join factor. -/
theorem uliftLeftJoinExtensionsIso_projection {K X : SSet.{u}} (p : K ⟶ X) :
    (uliftLeftJoinExtensionsIso.{u, v} p).hom ≫
        leftJoinExtensionsProjection ((SSet.uliftFunctor.{v, u}).map p) =
      (SSet.uliftFunctor.{v, u}).map (leftJoinExtensionsProjection p) := by
  let F := SSet.uliftFunctor.{v, u}
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let D := SSet.stdSimplex.obj d.unop
  let g : simplicialJoin D K ⟶ X := x.down.right
  let i := uliftStdJoinIso.{u, v} d.unop K
  let j := uliftStdIso.{u, v} d.unop
  have h : simplicialJoinInl _ (F.obj K) ≫ i.inv =
      j.inv ≫ F.map (simplicialJoinInl D K) := by
    apply (cancel_mono i.hom).mp
    rw [Category.assoc, i.inv_hom_id, Category.comp_id,
      Category.assoc, uliftStdJoinIso_inl, j.inv_hom_id_assoc]
  change SSet.yonedaEquiv (simplicialJoinInl _ (F.obj K) ≫
      i.inv ≫ F.map g ≫ 𝟙 _) =
    ULift.up (SSet.yonedaEquiv (simplicialJoinInl D K ≫ g))
  simp only [Category.comp_id]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  rfl

private theorem uliftPoint_diagram_eq {X : SSet.{u}} (x : X _⦋0⦌) :
    (uliftStdIso.{u, v} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{v, u}).map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      SSet.const (ULift.up x) := by
  apply SSet.yonedaEquiv.injective
  rfl

/-- The point overcategory of the lifted vertex is the lift of the original overcategory. -/
def uliftPointOvercategoryIso {X : SSet.{u}} (x : X _⦋0⦌) :
    (SSet.uliftFunctor.{v, u}).obj (leftJoinExtensions
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) ≅
    leftJoinExtensions (SSet.const (ULift.up x) :
      (Δ[0] : SSet.{max u v}) ⟶ (SSet.uliftFunctor.{v, u}).obj X) := by
  let F := SSet.uliftFunctor.{v, u}
  let p : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let k := (uliftStdIso.{u, v} ⦋0⦌).inv
  let : IsIso (leftJoinExtensionsRestrict k (F.map p)) := isIso_leftJoinExtensionsRestrict k _
  exact uliftLeftJoinExtensionsIso p ≪≫ asIso (leftJoinExtensionsRestrict k (F.map p)) ≪≫
    eqToIso (congrArg leftJoinExtensions (uliftPoint_diagram_eq.{u, v} x))

/-- The point-overcategory comparison is over the lifted ambient simplicial set. -/
theorem uliftPointOvercategoryIso_projection {X : SSet.{u}} (x : X _⦋0⦌) :
    (uliftPointOvercategoryIso.{u, v} x).hom ≫
        leftJoinExtensionsProjection (SSet.const (ULift.up x) :
          (Δ[0] : SSet.{max u v}) ⟶ (SSet.uliftFunctor.{v, u}).obj X) =
      (SSet.uliftFunctor.{v, u}).map (leftJoinExtensionsProjection
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) := by
  unfold uliftPointOvercategoryIso
  simp only [Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
  rw [leftJoinExtensions_transport_projection (uliftPoint_diagram_eq.{u, v} x),
    leftJoinExtensionsRestrict_projection, uliftLeftJoinExtensionsIso_projection]

/-- Enlarging the simplicial universe preserves and reflects κ-right exactness.
The target predicate tests all right fibrations in that larger universe. -/
theorem isKappaRightExact_ulift_iff {C D : SSet.{u}} (f : C ⟶ D) (κ : Cardinal.{w}) :
    IsKappaRightExact ((SSet.uliftFunctor.{v, u}).map f) κ ↔ IsKappaRightExact f κ := by
  let F := SSet.uliftFunctor.{v, u}
  refine ⟨IsKappaRightExact.of_ulift, fun hf ↦ ?_⟩
  let : (F.obj C).Quasicategory := (quasicategory_ulift_iff C).2 hf.sourceQuasicategory
  let : (F.obj D).Quasicategory := (quasicategory_ulift_iff D).2 hf.targetQuasicategory
  apply isKappaRightExact_of_pointOvercategoryPullback hf.isRegular
  intro y
  let x : D _⦋0⦌ := y.down
  let p := leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ D)
  let q := leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{max u v}) ⟶ F.obj D)
  let e := uliftPointOvercategoryIso.{u, v} x
  have hs : IsPullback (pullback.fst (F.map f) (F.map p))
      (pullback.snd (F.map f) (F.map p) ≫ e.hom) (F.map f) q :=
    (IsPullback.of_hasPullback (F.map f) (F.map p)).of_iso
      (Iso.refl _) (Iso.refl _) e (Iso.refl _)
      (by simp) (by simp) (by simp) (by
        rw [Iso.refl_hom, Category.comp_id]
        exact (uliftPointOvercategoryIso_projection.{u, v} x).symm)
  exact (isKappaFiltered_iff_of_iso hs.isoPullback κ).1
    ((isKappaFiltered_ulift_pullback_iff f p κ).2 (hf.pointOvercategoryPullback x))

end

end LeanFormalizations.Quasicategories
