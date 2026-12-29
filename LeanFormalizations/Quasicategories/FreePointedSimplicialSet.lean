module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Freely adding a point to a simplicial set

The first paragraph of Cisinski §3.8.8 uses the coproduct `X ⨿ Δ[0]`
marked by its right inclusion. Coproduct braiding identifies this functor
with the Mathlib coproduct adjunction in the opposite summand order.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

noncomputable section

/-- Freely point a simplicial set by the inclusion of the new right-hand summand. -/
@[expose]
def freePointedSSet : SSet.{u} ⥤ Under (Δ[0] : SSet.{u}) where
  obj X := Under.mk (coprod.inr : (Δ[0] : SSet.{u}) ⟶ X ⨿ Δ[0])
  map f := Under.homMk (coprod.map f (𝟙 (Δ[0] : SSet.{u}))) (by simp)
  map_id X := by
    ext : 1
    change coprod.map (𝟙 X) (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _
    simp
  map_comp f g := by
    ext : 1
    change coprod.map (f ≫ g) (𝟙 (Δ[0] : SSet.{u})) =
      coprod.map f (𝟙 (Δ[0] : SSet.{u})) ≫ coprod.map g (𝟙 (Δ[0] : SSet.{u}))
    apply coprod.hom_ext <;> simp

private def costarFreePointedIso (X : SSet.{u}) :
    (Under.costar (Δ[0] : SSet.{u})).obj X ≅ freePointedSSet.obj X := by
  let P := (Δ[0] : SSet.{u})
  have h : ((Under.costar P).obj X).hom = (coprod.inl : P ⟶ P ⨿ X) :=
    (Under.costar_obj_hom P X).trans (coprod.inl_desc _ _)
  refine Under.isoMk (coprod.braiding P X) ?_
  exact (congrArg (fun i : P ⟶ P ⨿ X ↦ i ≫ (coprod.braiding P X).hom) h).trans
    (by
      change (coprod.inl : P ⟶ P ⨿ X) ≫ coprod.desc coprod.inr coprod.inl = coprod.inr
      exact coprod.inl_desc _ _)

private def costarFreePointedNatIso :
    Under.costar (Δ[0] : SSet.{u}) ≅ freePointedSSet.{u} :=
  NatIso.ofComponents costarFreePointedIso (by
    intro X Y f
    ext : 1
    let P := (Δ[0] : SSet.{u})
    change coprod.map (𝟙 P) f ≫ (coprod.braiding P Y).hom =
      (coprod.braiding P X).hom ≫ coprod.map f (𝟙 P)
    apply coprod.hom_ext <;> simp [coprod.braiding])

/-- The actual free-point functor is left adjoint to forgetting the point. -/
def freePointedSSetAdjunction :
    freePointedSSet.{u} ⊣ Under.forget (Δ[0] : SSet.{u}) :=
  (Under.costarAdjForget _).ofNatIsoLeft costarFreePointedNatIso

private theorem costar_unit_app (X : SSet.{u}) :
    (Under.costarAdjForget (Δ[0] : SSet.{u})).unit.app X =
      (coprod.inr : X ⟶ (Δ[0] : SSet.{u}) ⨿ X) := by
  change (coprod.inr : X ⟶ (Δ[0] : SSet.{u}) ⨿ X) ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- The adjunction unit includes the original summand of the printed coproduct. -/
theorem freePointedSSetAdjunction_unit_app (X : SSet.{u}) :
    freePointedSSetAdjunction.unit.app X = (coprod.inl : X ⟶ X ⨿ (Δ[0] : SSet.{u})) := by
  let P := (Δ[0] : SSet.{u})
  change (Under.costarAdjForget P).unit.app X ≫ (coprod.braiding P X).hom = _
  exact (congrArg (fun i : X ⟶ P ⨿ X ↦ i ≫ (coprod.braiding P X).hom)
    (costar_unit_app X)).trans (coprod.inr_desc _ _)

/-- A map from the free pointed object restricts to its original summand. -/
theorem freePointedSSetAdjunction_homEquiv_apply (X : SSet.{u})
    (Y : Under (Δ[0] : SSet.{u})) (g : freePointedSSet.obj X ⟶ Y) :
    freePointedSSetAdjunction.homEquiv X Y g = coprod.inl ≫ g.right := by
  rw [Adjunction.homEquiv_unit, freePointedSSetAdjunction_unit_app]
  rfl

/-- The adjoint extension is the given map on the original summand and the
target marking on the new summand. -/
theorem freePointedSSetAdjunction_homEquiv_symm_right (X : SSet.{u})
    (Y : Under (Δ[0] : SSet.{u})) (f : X ⟶ Y.right) :
    ((freePointedSSetAdjunction.homEquiv X Y).symm f).right = coprod.desc f Y.hom := by
  let g := (freePointedSSetAdjunction.homEquiv X Y).symm f
  change g.right = _
  apply coprod.hom_ext
  · rw [coprod.inl_desc]
    exact (freePointedSSetAdjunction_homEquiv_apply X Y g).symm.trans
      ((freePointedSSetAdjunction.homEquiv X Y).apply_symm_apply f)
  · rw [coprod.inr_desc]
    exact Under.w g

end

end LeanFormalizations.Quasicategories
