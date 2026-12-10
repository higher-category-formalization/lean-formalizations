module

public import LeanFormalizations.Quasicategories.SimplicialJoinDegreewise

/-!
# Degenerate block simplices in a join

A degeneration in either block of the ordered cut of HTT Definition 1.2.8.1
gives a degeneration in the join. Thus only nondegenerate block simplices
can contribute to the count of nondegenerate simplices in Lemma 5.3.1.21.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

namespace AugmentedSSet

/-- An augmented simplex is degenerate if it comes from a shape with fewer vertices. -/
@[expose] def IsDegenerate (X : AugmentedSSet.{u}) {A : AugmentedSimplexCategory}
    (x : X.obj (op A)) : Prop :=
  ∃ (B : AugmentedSimplexCategory) (_ : vertexCount B < vertexCount A) (f : A ⟶ B),
    x ∈ Set.range (X.map f.op)

private theorem IsDegenerate.reindex {X : AugmentedSSet.{u}} {A A' : AugmentedSimplexCategory}
    {x : X.obj (op A)} (hx : X.IsDegenerate x) (e : A' ⟶ A)
    (he : vertexCount A = vertexCount A') : X.IsDegenerate (X.map e.op x) := by
  obtain ⟨B, hB, f, y, rfl⟩ := hx
  refine ⟨B, he ▸ hB, e ≫ f, y, ?_⟩
  simp [op_comp, Functor.map_comp]

/-- In ordinary degrees, augmented degeneracy is exactly simplicial-set degeneracy. -/
theorem isDegenerate_iff_mem_degenerate (X : AugmentedSSet.{u}) {n : ℕ}
    (x : X.obj (op (.of ⦋n⦌))) :
    X.IsDegenerate x ↔ x ∈ SSet.degenerate (inclusion.op ⋙ X) n := by
  constructor
  · rintro ⟨B, hB, f, y, rfl⟩
    cases B with
    | star => exact (WithInitial.false_of_to_star f).elim
    | of B =>
      cases B with
      | mk m =>
        have hmn : m < n := Nat.lt_of_succ_lt_succ hB
        exact ⟨m, hmn, WithInitial.down f, y, rfl⟩
  · rintro ⟨m, hm, f, y, rfl⟩
    exact ⟨.of ⦋m⦌, Nat.succ_lt_succ hm, inclusion.map f, y, rfl⟩

/-- The empty ordinal has no augmented degenerate simplices. -/
theorem not_isDegenerate_at_empty (X : AugmentedSSet.{u})
    (x : X.obj (op (.star : AugmentedSimplexCategory))) : ¬ X.IsDegenerate x :=
  fun ⟨_, h, _, _⟩ ↦ Nat.not_lt_zero _ h

end AugmentedSSet

private noncomputable def joinGenerator (X Y : AugmentedSSet.{u})
    {A B : AugmentedSimplexCategory} (p : X.obj (op A) × Y.obj (op B)) :
    (augmentedJoinBifunctor.obj (X, Y)).obj (op (A ⊗ B)) :=
  (augmentedOrdinalSum.lanUnit.app (X ⊠ Y)).app (op A, op B) p

private theorem joinGenerator_map (X Y : AugmentedSSet.{u})
    {A A' B B' : AugmentedSimplexCategory} (f : A ⟶ A') (g : B ⟶ B')
    (p : X.obj (op A') × Y.obj (op B')) :
    (augmentedJoinBifunctor.obj (X, Y)).map (f ⊗ₘ g).op (joinGenerator X Y p) =
      joinGenerator X Y (X.map f.op p.1, Y.map g.op p.2) := by
  let η := augmentedOrdinalSum.lanUnit.app (X ⊠ Y)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (η.naturality (f.op ×ₘ g.op)).symm p

private theorem joinGenerator_isDegenerate (X Y : AugmentedSSet.{u})
    {A B : AugmentedSimplexCategory} (p : X.obj (op A) × Y.obj (op B))
    (h : X.IsDegenerate p.1 ∨ Y.IsDegenerate p.2) :
    (augmentedJoinBifunctor.obj (X, Y)).IsDegenerate (joinGenerator X Y p) := by
  rcases p with ⟨x, y⟩
  rcases h with ⟨A', hA, f, x', rfl⟩ | ⟨B', hB, g, y', rfl⟩
  · refine ⟨A' ⊗ B, by simpa using Nat.add_lt_add_right hA (vertexCount B),
      f ⊗ₘ 𝟙 B, joinGenerator X Y (x', y), ?_⟩
    exact (joinGenerator_map X Y f (𝟙 B) (x', y)).trans
      (congrArg (fun z ↦ joinGenerator X Y (X.map f.op x', z))
        (types_congr_hom (Y.map_id (op B)) y))
  · refine ⟨A ⊗ B', by simpa using Nat.add_lt_add_left hB (vertexCount A),
      𝟙 A ⊗ₘ g, joinGenerator X Y (x, y'), ?_⟩
    exact (joinGenerator_map X Y (𝟙 A) g (x, y')).trans
      (congrArg (fun z ↦ joinGenerator X Y (z, Y.map g.op y'))
        (types_congr_hom (X.map_id (op A)) x))

local notation "ordinal" n => (WithInitial.of ⦋n⦌ : AugmentedSimplexCategory)

/-- If either block simplex of an ordinary cut is degenerate, the corresponding
simplex of the actual join is degenerate. -/
theorem simplicialJoinDegreeEquiv_mem_degenerate (X Y : SSet.{u}) {n : ℕ}
    (c : Fin (n + 2)) (p : simplicialJoinCutTerms X Y (op ⦋n⦌) c)
    (h : (terminalAugmentation.obj X).IsDegenerate p.1 ∨
      (terminalAugmentation.obj Y).IsDegenerate p.2) :
    simplicialJoinDegreeEquiv X Y (op ⦋n⦌) ⟨c, p⟩ ∈ (simplicialJoin X Y).degenerate n := by
  let F := terminalAugmentation.obj X
  let G := terminalAugmentation.obj Y
  let J := augmentedJoinBifunctor.obj (F, G)
  let j := joinCutObject (ordinal n) c
  have hsize : vertexCount (j.left.1.unop ⊗ j.left.2.unop) = vertexCount (ordinal n) := by
    refine (congrArg (fun pair : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ ↦
      vertexCount (pair.1.unop ⊗ pair.2.unop)) (joinCutObject_left (ordinal n) c)).trans ?_
    have hc : c.val ≤ n + 1 := Nat.le_of_lt_succ c.isLt
    change vertexCount (ofVertexCount c.val ⊗ ofVertexCount (n + 1 - c.val)) = n + 1
    simp only [vertexCount_tensor, vertexCount_ofVertexCount, Nat.add_sub_of_le hc]
  have hdeg := (joinGenerator_isDegenerate F G p h).reindex j.hom.unop hsize
  apply (AugmentedSSet.isDegenerate_iff_mem_degenerate J _).1
  rw [simplicialJoinDegreeEquiv_mk]
  exact hdeg

end LeanFormalizations.Quasicategories
