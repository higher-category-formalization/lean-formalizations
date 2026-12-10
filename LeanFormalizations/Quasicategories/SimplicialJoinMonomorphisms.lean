module

public import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Images of simplicial join maps

Using the degreewise formula for the join in HTT Definition 1.2.8.1,
the image of a map on joins is the product of the augmented images
within every cut. In particular the join of two monos is mono.
-/

public section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

local notation "ordinal" d => (WithInitial.of (Opposite.unop d) : AugmentedSimplexCategory)

/-- Each coordinate at its cut must lie in the image of the corresponding augmented map. -/
theorem simplicialJoin_map_mem_range_iff {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (d : SimplexCategoryᵒᵖ) (c : Fin (d.unop.len + 2)) (p : simplicialJoinCutTerms X' Y' d c) :
    simplicialJoinDegreeEquiv X' Y' d ⟨c, p⟩ ∈
        Set.range ((simplicialJoinBifunctor.map (f ×ₘ g)).app d) ↔
      p.1 ∈ Set.range ((terminalAugmentation.map f).app (joinCutObject (ordinal d) c).left.1) ∧
      p.2 ∈ Set.range ((terminalAugmentation.map g).app (joinCutObject (ordinal d) c).left.2) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨b, q⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
    rw [simplicialJoinDegreeEquiv_map] at hz
    have h := (simplicialJoinDegreeEquiv X' Y' d).injective hz
    have hb : b = c := congrArg Sigma.fst h
    subst b
    have hp := sigma_mk_injective h
    exact ⟨⟨q.1, congrArg Prod.fst hp⟩, ⟨q.2, congrArg Prod.snd hp⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨simplicialJoinDegreeEquiv X Y d ⟨c, (x, y)⟩, ?_⟩
    rw [simplicialJoinDegreeEquiv_map, hx, hy]

private theorem terminalAugmentation_map_injective {X X' : SSet.{u}} (f : X ⟶ X') [Mono f]
    (K : AugmentedSimplexCategoryᵒᵖ) :
    Function.Injective ((terminalAugmentation.map f).app K) := by
  rcases K with ⟨K⟩
  cases K with
  | star =>
    intro x y _
    exact @Subsingleton.elim PUnit inferInstance x y
  | of K => exact (mono_iff_injective (f.app (op K))).mp inferInstance

/-- The simplicial join of two monomorphisms is a monomorphism. -/
theorem simplicialJoin_map_mono {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    [Mono f] [Mono g] : Mono (simplicialJoinBifunctor.map (f ×ₘ g)) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro z w hz
  obtain ⟨⟨a, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  obtain ⟨⟨b, q⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective w
  simp only [simplicialJoinDegreeEquiv_map] at hz
  have h := (simplicialJoinDegreeEquiv X' Y' d).injective hz
  have hab : a = b := congrArg Sigma.fst h
  subst b
  have hp := sigma_mk_injective h
  have he : p = q :=
    Prod.ext (terminalAugmentation_map_injective f _ (congrArg Prod.fst hp))
      (terminalAugmentation_map_injective g _ (congrArg Prod.snd hp))
  rw [he]

-- The first vertex of [1] is omitted by the face δ₀.
private theorem missing_vertex (K : AugmentedSimplexCategoryᵒᵖ) (h : K = op (.of ⦋0⦌)) :
    ∃ x, x ∉ Set.range ((terminalAugmentation.{u}.map (SSet.stdSimplex.δ (0 : Fin 2))).app K) := by
  subst K
  change ∃ x : (Δ[1] : SSet.{u}).obj (op ⦋0⦌), x ∉ Set.range ((SSet.stdSimplex.δ (0 : Fin 2)).app _)
  refine ⟨SSet.stdSimplex.const 1 0 _, ?_⟩
  rintro ⟨w, hw⟩
  have he := congrArg (fun z ↦ SSet.stdSimplex.asOrderHom z 0) hw
  change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (SSet.stdSimplex.asOrderHom w 0) = 0 at he
  have hz : SSet.stdSimplex.asOrderHom w 0 = 0 :=
    @Subsingleton.elim (Fin 1) inferInstance _ _
  rw [hz] at he
  exact (by decide : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 ≠ 0) he

-- This missing coordinate makes a mixed degree-one join simplex miss the image.
example : ∃ p : simplicialJoinCutTerms (Δ[1] : SSet.{u}) Δ[0] (op ⦋1⦌) 1,
    simplicialJoinDegreeEquiv Δ[1] Δ[0] (op ⦋1⦌) ⟨1, p⟩ ∉
      Set.range ((simplicialJoinBifunctor.map (SSet.stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 Δ[0])).app
        (op ⦋1⦌)) := by
  let j := joinCutObject (.of ⦋1⦌) ⟨1, by decide⟩
  have h : j.left = (op (.of ⦋0⦌), op (.of ⦋0⦌)) := joinCutObject_left _ _
  obtain ⟨x, hx⟩ := missing_vertex.{u} j.left.1 (congrArg Prod.fst h)
  have hy : Nonempty ((terminalAugmentation.obj (Δ[0] : SSet.{u})).obj j.left.2) := by
    rw [congrArg Prod.snd h]
    exact ⟨SSet.stdSimplex.const 0 0 (op ⦋0⦌)⟩
  obtain ⟨y⟩ := hy
  refine ⟨(x, y), fun hm ↦ hx ?_⟩
  exact ((simplicialJoin_map_mem_range_iff _ _ _ _ _).1 hm).1

-- There is no image constraint on a factor evaluated at an empty segment.
example {X X' : SSet.{u}} (f : X ⟶ X') :
    Function.Surjective ((terminalAugmentation.map f).app (op WithInitial.star)) := by
  change Function.Surjective (id : PUnit → PUnit)
  exact Function.surjective_id

end LeanFormalizations.Quasicategories
