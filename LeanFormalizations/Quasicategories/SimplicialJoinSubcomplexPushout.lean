module

public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
public import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# A pushout of joined subcomplexes

The images of the joins with one subcomplex factor intersect in the
image of the join of both subcomplexes. Their union is the pushout
appearing in HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem augmented_id_mem_range (X : SSet.{u}) (K : AugmentedSimplexCategoryᵒᵖ)
    (z : (terminalAugmentation.obj X).obj K) :
    z ∈ Set.range ((terminalAugmentation.map (𝟙 X)).app K) := by
  refine ⟨z, ?_⟩
  have h := NatTrans.congr_app (CategoryTheory.Functor.map_id terminalAugmentation X) K
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h z

/-- The intersection of the images obtained from either subcomplex factor is
the image of the join of the two subcomplexes. -/
theorem simplicialJoin_range_subcomplex_inf {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)) ⊓
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)) =
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ B.ι)) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  change (_ ∈ Set.range ((simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)).app d) ∧
      _ ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)).app d)) ↔
    _ ∈ Set.range ((simplicialJoinBifunctor.map (A.ι ×ₘ B.ι)).app d)
  simp only [simplicialJoin_map_mem_range_iff]
  constructor
  · rintro ⟨⟨hA, _⟩, ⟨_, hB⟩⟩
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    exact ⟨⟨hA, augmented_id_mem_range Y _ p.2⟩, ⟨augmented_id_mem_range X _ p.1, hB⟩⟩

/-- The maps from the join of both subcomplexes exhibit the union of the joined
images as a pushout of the actual simplicial maps. -/
theorem simplicialJoin_subcomplex_isPushout {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    {Q : (simplicialJoin X Y).Subcomplex}
    (hQ : SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)) ⊔
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)) = Q) :
    IsPushout (simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet)))
      (Q.lift (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)) (hQ ▸ le_sup_left))
      (Q.lift (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)) (hQ ▸ le_sup_right)) := by
  let f := simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι)
  let g := simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet))
  let a := simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)
  let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)
  let c := simplicialJoinBifunctor.map (A.ι ×ₘ B.ι)
  have h₁ : f ≫ a = c := by
    dsimp only [f, a, c]
    rw [← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (Category.id_comp _) (Category.comp_id _))
  have h₂ : g ≫ b = c := by
    dsimp only [g, b, c]
    rw [← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (Category.comp_id _) (Category.id_comp _))
  have w : CommSq f g a b := ⟨h₁.trans h₂.symm⟩
  have : Mono a := simplicialJoin_map_mono A.ι (𝟙 Y)
  have : Mono b := simplicialJoin_map_mono (𝟙 X) B.ι
  have : Mono (f ≫ a) := by
    rw [h₁]
    exact simplicialJoin_map_mono A.ι B.ι
  exact SSet.Subcomplex.isPushout_of_range_sup_inf w hQ (by
    rw [h₁]
    exact simplicialJoin_range_subcomplex_inf A B)

-- The two proper endpoint faces of the walking arrows give a pushout in their join.
example :
    let A : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {0}
    let B : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {1}
    let a := simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Δ[1])
    let b := simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ B.ι)
    let Q := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
    IsPushout (simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet)))
      (Q.lift a le_sup_left) (Q.lift b le_sup_right) :=
  simplicialJoin_subcomplex_isPushout _ _ rfl

end LeanFormalizations.Quasicategories
