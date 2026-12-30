module

public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
public import LeanFormalizations.Quasicategories.OvercategoryRestriction
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# The overcategory of a joined diagram

Cisinski 3.4.15 (printed p. 103, 30 July 2026). Fix a map from a join
to a simplicial set. The overcategory of the whole joined diagram is
the overcategory of the first factor transposed into the slice over
the second factor. The reassociation comparison retains both fixed
inclusions.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {P K X : SSet.{u}}

/-- Transpose the first factor of a joined diagram into the slice of
its restriction to the second factor. -/
def leftJoinExtensionsJoinTranspose (r : simplicialJoin P K ⟶ X) :
    P ⟶ leftJoinExtensions (simplicialJoinInr P K ≫ r) :=
  (simplicialJoinUnderRightAdjunction K).homEquiv P (Under.mk (simplicialJoinInr P K ≫ r))
    (Under.homMk r rfl)

/-- The transposed diagram projects to the actual first inclusion. -/
theorem leftJoinExtensionsJoinTranspose_projection (r : simplicialJoin P K ⟶ X) :
    leftJoinExtensionsJoinTranspose r ≫ leftJoinExtensionsProjection (simplicialJoinInr P K ≫ r) =
      simplicialJoinInl P K ≫ r :=
  simplicialJoinUnderRight_homEquiv_projection
    (Under.homMk (U := (simplicialJoinUnderRight K).obj P)
      (V := Under.mk (simplicialJoinInr P K ≫ r)) r rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem joinedBoundary_iff {Q : SSet.{u}} (p : K ⟶ X)
    (r : (simplicialJoinUnderRight K).obj P ⟶ Under.mk p)
    (f : (simplicialJoinUnderRight K).obj (simplicialJoin Q P) ⟶ Under.mk p) :
    simplicialJoinInr Q P ≫
        (simplicialJoinUnderRightAdjunction K).homEquiv (simplicialJoin Q P) (Under.mk p) f =
      (simplicialJoinUnderRightAdjunction K).homEquiv P (Under.mk p) r ↔
        simplicialJoinBifunctor.map (simplicialJoinInr Q P ×ₘ 𝟙 K) ≫ f.right = r.right := by
  let adj := simplicialJoinUnderRightAdjunction K
  rw [← adj.homEquiv_naturality_left (simplicialJoinInr Q P) f]
  constructor
  · intro h
    exact congrArg Under.Hom.right ((adj.homEquiv P (Under.mk p)).injective h)
  · intro h
    exact congrArg (adj.homEquiv P (Under.mk p)) (Under.UnderMorphism.ext h)

set_option backward.isDefEq.respectTransparency false in
private def joinedOvercategoryProbes (Q : SSet.{u}) (p : K ⟶ X)
    (r : (simplicialJoinUnderRight K).obj P ⟶ Under.mk p) :
    ((simplicialJoinUnderRight P).obj Q ⟶
      Under.mk ((simplicialJoinUnderRightAdjunction K).homEquiv P (Under.mk p) r)) ≃
      ((simplicialJoinUnderRight (simplicialJoin P K)).obj Q ⟶ Under.mk r.right) := by
  let reassociate := simplicialJoinAssociator Q P K
  let adj := simplicialJoinUnderRightAdjunction K
  let transpose := adj.homEquiv (simplicialJoin Q P) (Under.mk p)
  let iterated := Under.mk (adj.homEquiv P (Under.mk p) r)
  let whole := Under.mk r.right
  have lastBoundary : simplicialJoinInr (simplicialJoin Q P) K ≫ reassociate.hom =
      simplicialJoinInr P K ≫ simplicialJoinInr Q (simplicialJoin P K) := by
    rw [← simplicialJoinMapInr_comp_associator Q P K, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
  have fixedLast : simplicialJoinInr P K ≫ r.right = p := Under.w r
  let extend : ((simplicialJoinUnderRight P).obj Q ⟶ iterated) →
      ((simplicialJoinUnderRight (simplicialJoin P K)).obj Q ⟶ whole) := fun f ↦
    let lifted := transpose.symm f.right
    let t : simplicialJoin (simplicialJoin Q P) K ⟶ X := lifted.right
    let boundary : simplicialJoin P K ⟶ X := r.right
    Under.homMk (reassociate.inv ≫ t) (by
      change simplicialJoinInr Q (simplicialJoin P K) ≫ reassociate.inv ≫ t = boundary
      rw [← simplicialJoinMapInr_comp_associator Q P K, Category.assoc,
        ← Category.assoc reassociate.hom, reassociate.hom_inv_id, Category.id_comp]
      exact (joinedBoundary_iff p r lifted).mp (by
        rw [show transpose lifted = f.right from transpose.apply_symm_apply _]
        exact Under.w f))
  let asExtension :
      ((simplicialJoinUnderRight (simplicialJoin P K)).obj Q ⟶ whole) →
      ((simplicialJoinUnderRight K).obj (simplicialJoin Q P) ⟶ Under.mk p) := fun f ↦
    let t : simplicialJoin Q (simplicialJoin P K) ⟶ X := f.right
    have h : simplicialJoinInr Q (simplicialJoin P K) ≫ t = r.right := Under.w f
    Under.homMk (reassociate.hom ≫ t) (by
      change simplicialJoinInr (simplicialJoin Q P) K ≫ reassociate.hom ≫ t = p
      rw [← Category.assoc, lastBoundary, Category.assoc, h, fixedLast])
  let restrict :
      ((simplicialJoinUnderRight (simplicialJoin P K)).obj Q ⟶ whole) →
      ((simplicialJoinUnderRight P).obj Q ⟶ iterated) := fun f ↦
    let t : simplicialJoin Q (simplicialJoin P K) ⟶ X := f.right
    have h : simplicialJoinInr Q (simplicialJoin P K) ≫ t = r.right := Under.w f
    Under.homMk (transpose (asExtension f)) ((joinedBoundary_iff p r (asExtension f)).mpr (by
      change simplicialJoinBifunctor.map (simplicialJoinInr Q P ×ₘ 𝟙 K) ≫ reassociate.hom ≫ t = _
      rw [← Category.assoc, simplicialJoinMapInr_comp_associator, h]))
  refine ⟨extend, restrict, ?_, ?_⟩
  · intro f
    apply Under.UnderMorphism.ext
    let lifted := transpose.symm f.right
    have h : (restrict (extend f)).right = transpose lifted := by
      apply congrArg transpose
      apply Under.UnderMorphism.ext
      change reassociate.hom ≫ reassociate.inv ≫ lifted.right = lifted.right
      simp
    exact h.trans (transpose.apply_symm_apply _)
  · intro f
    apply Under.UnderMorphism.ext
    let lifted := asExtension f
    change reassociate.inv ≫ (transpose.symm (transpose lifted)).right = f.right
    rw [transpose.symm_apply_apply]
    change reassociate.inv ≫ reassociate.hom ≫ f.right = f.right
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem joinedOvercategoryProbes_naturality {Q R : SSet.{u}} (p : K ⟶ X)
    (r : (simplicialJoinUnderRight K).obj P ⟶ Under.mk p) (k : R ⟶ Q)
    (f : (simplicialJoinUnderRight P).obj Q ⟶
      Under.mk ((simplicialJoinUnderRightAdjunction K).homEquiv P (Under.mk p) r)) :
    joinedOvercategoryProbes R p r ((simplicialJoinUnderRight P).map k ≫ f) =
      (simplicialJoinUnderRight (simplicialJoin P K)).map k ≫
        joinedOvercategoryProbes Q p r f := by
  let adj := simplicialJoinUnderRightAdjunction K
  let a := Under.mk p
  let lifted := (adj.homEquiv (simplicialJoin Q P) a).symm f.right
  let i := simplicialJoinBifunctor.map (k ×ₘ 𝟙 P)
  have commute : simplicialJoinBifunctor.map (k ×ₘ 𝟙 (simplicialJoin P K)) ≫
        (simplicialJoinAssociator Q P K).inv =
      (simplicialJoinAssociator R P K).inv ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 K) := by
    have h := simplicialJoinAssociator_naturality k (𝟙 P) (𝟙 K)
    rw [show simplicialJoinBifunctor.map (𝟙 P ×ₘ 𝟙 K) = 𝟙 (simplicialJoin P K)
      from simplicialJoinBifunctor.map_id (P, K)] at h
    apply (cancel_mono (simplicialJoinAssociator Q P K).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    change _ = (simplicialJoinAssociator R P K).inv ≫
      (simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (k ×ₘ 𝟙 P) ×ₘ 𝟙 K) ≫
        (simplicialJoinAssociator Q P K).hom)
    rw [h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  apply Under.UnderMorphism.ext
  change (simplicialJoinAssociator R P K).inv ≫
      ((adj.homEquiv (simplicialJoin R P) a).symm (i ≫ f.right)).right =
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 (simplicialJoin P K)) ≫
      (simplicialJoinAssociator Q P K).inv ≫ lifted.right
  rw [adj.homEquiv_naturality_left_symm, ← Category.assoc, commute, Category.assoc]
  rfl

/-- Reassociating the join gives the canonical isomorphism from the overcategory
of the whole joined diagram to the iterated overcategory. -/
def leftJoinExtensionsJoinIso (r : simplicialJoin P K ⟶ X) :
    leftJoinExtensions r ≅ leftJoinExtensions (leftJoinExtensionsJoinTranspose r) := by
  let p := simplicialJoinInr P K ≫ r
  let base : (simplicialJoinUnderRight K).obj P ⟶ Under.mk p := Under.homMk r rfl
  exact (NatIso.ofComponents
    (fun d ↦ (joinedOvercategoryProbes (SSet.stdSimplex.obj d.unop) p base).toIso)
    (by
      intro d e f
      apply ConcreteCategory.hom_ext
      intro x
      exact joinedOvercategoryProbes_naturality p base (SSet.stdSimplex.map f.unop) x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The projection of the iterated overcategory is restriction along the
second factor of the joined diagram. -/
theorem leftJoinExtensionsJoinIso_inv_restrict (r : simplicialJoin P K ⟶ X) :
    (leftJoinExtensionsJoinIso r).inv ≫ leftJoinExtensionsRestrict (simplicialJoinInr P K) r =
      leftJoinExtensionsProjection (leftJoinExtensionsJoinTranspose r) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  apply Under.UnderMorphism.ext
  let Q : SSet.{u} := SSet.stdSimplex.obj d.unop
  let p := simplicialJoinInr P K ≫ r
  let t : simplicialJoin Q P ⟶ leftJoinExtensions p := a.right
  let adj := simplicialJoinUnderRightAdjunction K
  let e := adj.homEquiv (simplicialJoin Q P) (Under.mk p)
  let lift := e.symm t
  let lifted : simplicialJoin (simplicialJoin Q P) K ⟶ X := lift.right
  let z : (simplicialJoin Q P).obj d := SSet.yonedaEquiv (simplicialJoinInl Q P)
  have hz : SSet.yonedaEquiv.symm z = simplicialJoinInl Q P :=
    Equiv.symm_apply_apply _ _
  have hlift : ((e lift).app d z).right =
      simplicialJoinBifunctor.map (simplicialJoinInl Q P ×ₘ 𝟙 K) ≫ lifted := by
    change (((simplicialJoinUnderRightAdjunction K).homEquiv (simplicialJoin Q P)
      (Under.mk p) lift).app d z).right = _
    rw [simplicialJoinUnderRight_homEquiv_app_right, hz]
  have ht : e lift = t := e.apply_symm_apply t
  change simplicialJoinBifunctor.map (𝟙 Q ×ₘ simplicialJoinInr P K) ≫
      (simplicialJoinAssociator Q P K).inv ≫ lifted =
    (SSet.yonedaEquiv (simplicialJoinInl Q P ≫ t)).right
  rw [SSet.yonedaEquiv_comp]
  change _ = (t.app d z).right
  calc
    _ = simplicialJoinBifunctor.map (simplicialJoinInl Q P ×ₘ 𝟙 K) ≫ lifted := by
      rw [← simplicialJoinMapInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc]
    _ = (t.app d z).right := by
      rw [← ht]
      exact hlift.symm

end

end LeanFormalizations.Quasicategories
