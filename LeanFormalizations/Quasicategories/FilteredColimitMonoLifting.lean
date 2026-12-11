module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Lifting monomorphisms after filtered colimits

The two maps of a lifting problem against a boundary inclusion factor
through stages because its boundary and simplex are finitely presentable.
The equality of the two composites holds at a common later stage, where
the given lifting property supplies the lift of the actual colimit square.
This is the trivial-fibration part of the gluing used for the skeletal
comparison in HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace SSet

private theorem hasLiftingProperty_colimitMap_of_finite {J : Type u} [SmallCategory J]
    [IsFiltered J] {F G : J ⥤ SSet.{u}} (p : F ⟶ G) {A B : SSet.{u}}
    [IsFinitelyPresentable.{u} A] [IsFinitelyPresentable.{u} B] (j : A ⟶ B)
    (hp : ∀ i, HasLiftingProperty j (p.app i)) : HasLiftingProperty j (colimMap p) := by
  constructor
  intro a b sq
  obtain ⟨m, x, hx⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit F) a
  obtain ⟨n, y, hy⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (colimit.isColimit G) b
  change x ≫ colimit.ι F m = a at hx
  change y ≫ colimit.ι G n = b at hy
  have compare : (x ≫ p.app m) ≫ colimit.ι G m = (j ≫ y) ≫ colimit.ι G n := by
    rw [Category.assoc, ← ι_colimMap, ← Category.assoc, hx, sq.w, Category.assoc, hy]
  obtain ⟨k, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (colimit.isColimit G) (x ≫ p.app m) (j ≫ y) compare
  let a' := x ≫ F.map u
  let b' := y ≫ G.map v
  have sk : CommSq a' j (p.app k) b' := ⟨by
    change (x ≫ F.map u) ≫ p.app k = j ≫ y ≫ G.map v
    rw [Category.assoc, p.naturality, ← Category.assoc, ← Category.assoc j y]
    exact huv⟩
  let lk := (hp k).sq_hasLift sk
  let l := sk.lift
  refine CommSq.HasLift.mk' ⟨l ≫ colimit.ι F k, ?_, ?_⟩
  · rw [← Category.assoc, show j ≫ l = a' from sk.fac_left]
    change (x ≫ F.map u) ≫ colimit.ι F k = a
    rwa [Category.assoc, colimit.w]
  · rw [Category.assoc, ι_colimMap, ← Category.assoc,
      show l ≫ p.app k = b' from sk.fac_right]
    change (y ≫ G.map v) ≫ colimit.ι G k = b
    rwa [Category.assoc, colimit.w]

/-- A filtered colimit of maps lifting all simplicial monomorphisms lifts
all simplicial monomorphisms, on the actual induced colimit map. -/
theorem rlp_monomorphisms_colimitMap_of_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ SSet.{u}} (p : F ⟶ G)
    (hp : ∀ j, (monomorphisms SSet.{u}).rlp (p.app j)) :
    (monomorphisms SSet.{u}).rlp (colimMap p) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_colimitMap_of_finite p (boundary.{u} n).ι
    (fun i ↦ hp i _ (monomorphisms.infer_property _))

end SSet
