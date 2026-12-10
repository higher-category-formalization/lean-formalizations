module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pushout squares from simplicial ranges

A square of maps into a common ambient simplicial set can be compared to
the intersection and union of its range subcomplexes. This transports the
subcomplex pushout to the actual domain objects and their induced maps.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace SSet.Subcomplex

/-- If the intersection of the two ranges is the range of the common source,
their maps to the union form a pushout of the given simplicial maps. -/
theorem isPushout_of_range_sup_inf {Z X Y T : SSet.{u}}
    {f : Z ⟶ X} {g : Z ⟶ Y} {a : X ⟶ T} {b : Y ⟶ T}
    [Mono a] [Mono b] [Mono (f ≫ a)] (w : CommSq f g a b) {Q : T.Subcomplex}
    (hsup : range a ⊔ range b = Q) (hinf : range a ⊓ range b = range (f ≫ a)) :
    IsPushout f g
      (Q.lift a (hsup ▸ le_sup_left))
      (Q.lift b (hsup ▸ le_sup_right)) := by
  let sq : BicartSq (range (f ≫ a)) (range a) (range b) Q := ⟨hsup, hinf⟩
  refine sq.isPushout.of_iso' (asIso (toRange (f ≫ a))) (asIso (toRange a))
    (asIso (toRange b)) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_mono (range a).ι).1
    simp [Category.assoc]
  · apply (cancel_mono (range b).ι).1
    simpa [Category.assoc] using w.w
  · apply (cancel_mono Q.ι).1
    simp [Category.assoc]
  · apply (cancel_mono Q.ι).1
    simp [Category.assoc]

-- The two adjacent edges of [2] give the pushout over their common middle vertex.
example :
    let M : (Δ[2] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {1}
    let L : (Δ[2] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {0, 1}
    let R : (Δ[2] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {1, 2}
    let f : (M : SSet) ⟶ L := homOfLE ((SSet.stdSimplex.face_le_face_iff _ _).2 (by decide))
    let g : (M : SSet) ⟶ R := homOfLE ((SSet.stdSimplex.face_le_face_iff _ _).2 (by decide))
    IsPushout f g (homOfLE (S₁ := L) (S₂ := L ⊔ R) le_sup_left)
      (homOfLE (S₁ := R) (S₂ := L ⊔ R) le_sup_right) := by
  dsimp only
  apply isPushout_of_range_sup_inf (a := (SSet.stdSimplex.face {0, 1}).ι)
    (b := (SSet.stdSimplex.face {1, 2}).ι)
  · exact ⟨rfl⟩
  · simp only [Subfunctor.range_ι]
  · simp only [homOfLE_ι, Subfunctor.range_ι, SSet.stdSimplex.face_inter_face]
    congr 1

end SSet.Subcomplex
