module

public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
public import LeanFormalizations.Quasicategories.UndercategoryRestriction

/-!
# The undercategory of a joined diagram

Cisinski 3.4.15 (printed p. 103, 30 July 2026). The undercategory of a
map out of a join is the undercategory of the second factor transposed
into the slice under the first factor. The comparison identifies the
iterated projection with restriction along the actual first inclusion.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {S T X : SSet.{u}}

/-- Transpose the second factor into the undercategory of the first restriction. -/
def joinExtensionsJoinTranspose (r : simplicialJoin S T ⟶ X) :
    T ⟶ joinExtensions (simplicialJoinInl S T ≫ r) :=
  (simplicialJoinUnderLeftAdjunction S).homEquiv T (Under.mk (simplicialJoinInl S T ≫ r))
    (Under.homMk r rfl)

/-- The transpose projects to the actual second restriction. -/
theorem joinExtensionsJoinTranspose_projection (r : simplicialJoin S T ⟶ X) :
    joinExtensionsJoinTranspose r ≫ joinExtensionsProjection (simplicialJoinInl S T ≫ r) =
      simplicialJoinInr S T ≫ r :=
  simplicialJoinUnderLeft_homEquiv_projection
    (Under.homMk (U := (simplicialJoinUnderLeft S).obj T)
      (V := Under.mk (simplicialJoinInl S T ≫ r)) r rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem transpose_preserves_boundary {Q : SSet.{u}} (s : S ⟶ X)
    (r : (simplicialJoinUnderLeft S).obj T ⟶ Under.mk s)
    (f : (simplicialJoinUnderLeft S).obj (simplicialJoin T Q) ⟶ Under.mk s) :
    simplicialJoinInl T Q ≫
        (simplicialJoinUnderLeftAdjunction S).homEquiv (simplicialJoin T Q) (Under.mk s) f =
      (simplicialJoinUnderLeftAdjunction S).homEquiv T (Under.mk s) r ↔
        simplicialJoinBifunctor.map (𝟙 S ×ₘ simplicialJoinInl T Q) ≫ f.right = r.right := by
  let adj := simplicialJoinUnderLeftAdjunction S
  rw [← adj.homEquiv_naturality_left (simplicialJoinInl T Q) f]
  constructor
  · intro h
    exact congrArg Under.Hom.right ((adj.homEquiv T (Under.mk s)).injective h)
  · intro h
    exact congrArg (adj.homEquiv T (Under.mk s)) (Under.UnderMorphism.ext h)

set_option backward.isDefEq.respectTransparency false in
private def joinedUndercategoryProbes (Q : SSet.{u}) (s : S ⟶ X)
    (r : (simplicialJoinUnderLeft S).obj T ⟶ Under.mk s) :
    ((simplicialJoinUnderLeft T).obj Q ⟶
      Under.mk ((simplicialJoinUnderLeftAdjunction S).homEquiv T (Under.mk s) r)) ≃
      ((simplicialJoinUnderLeft (simplicialJoin S T)).obj Q ⟶ Under.mk r.right) := by
  let associator := simplicialJoinAssociator S T Q
  let adj := simplicialJoinUnderLeftAdjunction S
  let transpose := adj.homEquiv (simplicialJoin T Q) (Under.mk s)
  let iterated := Under.mk (adj.homEquiv T (Under.mk s) r)
  let whole := Under.mk r.right
  have firstBoundary : simplicialJoinInl S T ≫ simplicialJoinInl (simplicialJoin S T) Q ≫
      associator.hom = simplicialJoinInl S (simplicialJoin T Q) := by
    dsimp only [associator]
    rw [simplicialJoinInl_comp_associator, simplicialJoinInl_naturality, Category.id_comp]
  let extend : ((simplicialJoinUnderLeft T).obj Q ⟶ iterated) →
      ((simplicialJoinUnderLeft (simplicialJoin S T)).obj Q ⟶ whole) := fun f ↦
    let lifted := transpose.symm f.right
    Under.homMk (associator.hom ≫ lifted.right) (by
      change simplicialJoinInl (simplicialJoin S T) Q ≫ associator.hom ≫ lifted.right = r.right
      rw [← Category.assoc, simplicialJoinInl_comp_associator]
      exact (transpose_preserves_boundary s r lifted).mp (by
        rw [show transpose lifted = f.right from transpose.apply_symm_apply _]
        exact Under.w f))
  let asExtension : ((simplicialJoinUnderLeft (simplicialJoin S T)).obj Q ⟶ whole) →
      ((simplicialJoinUnderLeft S).obj (simplicialJoin T Q) ⟶ Under.mk s) := fun f ↦
    Under.homMk (associator.inv ≫ f.right) (by
      change simplicialJoinInl S (simplicialJoin T Q) ≫ associator.inv ≫ f.right = s
      have h : simplicialJoinInl (simplicialJoin S T) Q ≫ f.right = r.right := Under.w f
      rw [← firstBoundary]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, h]
      exact Under.w r)
  let restrict : ((simplicialJoinUnderLeft (simplicialJoin S T)).obj Q ⟶ whole) →
      ((simplicialJoinUnderLeft T).obj Q ⟶ iterated) := fun f ↦
    Under.homMk (transpose (asExtension f)) ((transpose_preserves_boundary s r (asExtension f)).mpr (by
      change simplicialJoinBifunctor.map (𝟙 S ×ₘ simplicialJoinInl T Q) ≫
        associator.inv ≫ f.right = r.right
      rw [← simplicialJoinInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc]
      exact Under.w f))
  refine ⟨extend, restrict, ?_, ?_⟩
  · intro f
    apply Under.UnderMorphism.ext
    let lifted := transpose.symm f.right
    have h : (restrict (extend f)).right = transpose lifted := by
      apply congrArg transpose
      apply Under.UnderMorphism.ext
      change associator.inv ≫ associator.hom ≫ lifted.right = lifted.right
      simp
    exact h.trans (transpose.apply_symm_apply _)
  · intro f
    apply Under.UnderMorphism.ext
    let lifted := asExtension f
    change associator.hom ≫ (transpose.symm (transpose lifted)).right = f.right
    rw [transpose.symm_apply_apply]
    change associator.hom ≫ associator.inv ≫ f.right = f.right
    simp

set_option backward.isDefEq.respectTransparency false in
private theorem joinedUndercategoryProbes_naturality {Q R : SSet.{u}} (s : S ⟶ X)
    (r : (simplicialJoinUnderLeft S).obj T ⟶ Under.mk s) (k : R ⟶ Q)
    (f : (simplicialJoinUnderLeft T).obj Q ⟶
      Under.mk ((simplicialJoinUnderLeftAdjunction S).homEquiv T (Under.mk s) r)) :
    joinedUndercategoryProbes R s r ((simplicialJoinUnderLeft T).map k ≫ f) =
      (simplicialJoinUnderLeft (simplicialJoin S T)).map k ≫
        joinedUndercategoryProbes Q s r f := by
  let adj := simplicialJoinUnderLeftAdjunction S
  let lifted := (adj.homEquiv (simplicialJoin T Q) (Under.mk s)).symm f.right
  let i := simplicialJoinBifunctor.map (𝟙 T ×ₘ k)
  have h := simplicialJoinAssociator_naturality (𝟙 S) (𝟙 T) k
  rw [show simplicialJoinBifunctor.map (𝟙 S ×ₘ 𝟙 T) = 𝟙 (simplicialJoin S T)
    from simplicialJoinBifunctor.map_id (S, T)] at h
  apply Under.UnderMorphism.ext
  change (simplicialJoinAssociator S T R).hom ≫
      ((adj.homEquiv (simplicialJoin T R) (Under.mk s)).symm (i ≫ f.right)).right =
    simplicialJoinBifunctor.map (𝟙 (simplicialJoin S T) ×ₘ k) ≫
      (simplicialJoinAssociator S T Q).hom ≫ lifted.right
  rw [adj.homEquiv_naturality_left_symm, ← Category.assoc, h, Category.assoc]
  rfl

/-- Reassociating the join identifies its undercategory with the iterated undercategory. -/
def joinExtensionsJoinIso (r : simplicialJoin S T ⟶ X) :
    joinExtensions r ≅ joinExtensions (joinExtensionsJoinTranspose r) := by
  let s := simplicialJoinInl S T ≫ r
  let base : (simplicialJoinUnderLeft S).obj T ⟶ Under.mk s := Under.homMk r rfl
  exact (NatIso.ofComponents
    (fun d ↦ (joinedUndercategoryProbes (SSet.stdSimplex.obj d.unop) s base).toIso)
    (by
      intro d e f
      apply ConcreteCategory.hom_ext
      intro x
      exact joinedUndercategoryProbes_naturality s base (SSet.stdSimplex.map f.unop) x)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Projection to the first undercategory is restriction along the first factor. -/
theorem joinExtensionsJoinIso_inv_restrict (r : simplicialJoin S T ⟶ X) :
    (joinExtensionsJoinIso r).inv ≫ joinExtensionsRestrict (simplicialJoinInl S T) r =
      joinExtensionsProjection (joinExtensionsJoinTranspose r) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  apply Under.UnderMorphism.ext
  let Q : SSet.{u} := SSet.stdSimplex.obj d.unop
  let s := simplicialJoinInl S T ≫ r
  let t : simplicialJoin T Q ⟶ joinExtensions s := a.right
  let adj := simplicialJoinUnderLeftAdjunction S
  let e := adj.homEquiv (simplicialJoin T Q) (Under.mk s)
  let lift := e.symm t
  let z : (simplicialJoin T Q).obj d := SSet.yonedaEquiv (simplicialJoinInr T Q)
  have hz : SSet.yonedaEquiv.symm z = simplicialJoinInr T Q := Equiv.symm_apply_apply _ _
  have hlift : ((e lift).app d z).right =
      simplicialJoinBifunctor.map (𝟙 S ×ₘ simplicialJoinInr T Q) ≫ lift.right := by
    change (((simplicialJoinUnderLeftAdjunction S).homEquiv (simplicialJoin T Q)
      (Under.mk s) lift).app d z).right = _
    rw [simplicialJoinUnderLeft_homEquiv_app_right, hz]
  have ht : e lift = t := e.apply_symm_apply t
  change simplicialJoinBifunctor.map (simplicialJoinInl S T ×ₘ 𝟙 Q) ≫
      (simplicialJoinAssociator S T Q).hom ≫ lift.right =
    (SSet.yonedaEquiv (simplicialJoinInr T Q ≫ t)).right
  rw [SSet.yonedaEquiv_comp, ← Category.assoc, simplicialJoinMapInl_comp_associator]
  change _ = (t.app d z).right
  rw [← ht]
  exact hlift.symm

end

end LeanFormalizations.Quasicategories
