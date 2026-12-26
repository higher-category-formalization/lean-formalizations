module

public import LeanFormalizations.InfinityCosmos.WalkingAdjunctionRestriction
public import LeanFormalizations.InfinityCosmos.WalkingDegeneracyImage

/-!
# The two marked triangles of a coherent adjunction

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Example 3.1.11 and (3.1.12) for α(2) and its reflection β(2). The right
triangle is α and the left triangle is β. The long edges are degeneracies
of the original arrows. No replacement of either marked 1-simplex is needed.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Opposite MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunction

open Quasicategories.RightMappingComparison Quasicategories.FixedFunctionMappingSpace

noncomputable section

variable {C D E : SCat.{u}} {x y : C}

/-- Two selected fillers with their six boundary equations, in any simplicial category. -/
structure Triangles (b : Boundary x y) where
  left : (x ⟶[SSet] y) _⦋2⦌
  right : (y ⟶[SSet] x) _⦋2⦌
  left₂ : (x ⟶[SSet] y).δ 2 left =
    (eComp SSet x x y).app (op ⦋1⦌) (b.η.edge, (x ⟶[SSet] y).σ 0 b.left)
  left₁ : (x ⟶[SSet] y).δ 1 left = (x ⟶[SSet] y).σ 0 b.left
  left₀ : (x ⟶[SSet] y).δ 0 left =
    (eComp SSet x y y).app (op ⦋1⦌) ((x ⟶[SSet] y).σ 0 b.left, b.ε.edge)
  right₂ : (y ⟶[SSet] x).δ 2 right =
    (eComp SSet y x x).app (op ⦋1⦌) ((y ⟶[SSet] x).σ 0 b.right, b.η.edge)
  right₁ : (y ⟶[SSet] x).δ 1 right = (y ⟶[SSet] x).σ 0 b.right
  right₀ : (y ⟶[SSet] x).δ 0 right =
    (eComp SSet y y x).app (op ⦋1⦌) (b.ε.edge, (y ⟶[SSet] x).σ 0 b.right)

namespace Triangles

variable {b : Boundary x y}

private theorem map_pair (F : EnrichedFunctor SSet C D) {z : C}
    (a : (x ⟶[SSet] y) _⦋1⦌) (c : (y ⟶[SSet] z) _⦋1⦌) :
    (F.map x z).app (op ⦋1⦌) ((eComp SSet x y z).app (op ⦋1⦌) (a, c)) =
      (eComp SSet (F.obj x) (F.obj y) (F.obj z)).app (op ⦋1⦌)
        ((F.map x y).app (op ⦋1⦌) a, (F.map y z).app (op ⦋1⦌) c) :=
  let ac : ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] z)).obj (op ⦋1⦌) := (a, c)
  ConcreteCategory.congr_hom (congr_app (F.map_comp x y z) (op ⦋1⦌)) ac

/-- Postcompose the two chosen triangles, keeping the images of the four generators. -/
def map (p : Triangles b) (F : EnrichedFunctor SSet C D) : Triangles (b.map F) where
  left := (F.map x y).app _ p.left
  right := (F.map y x).app _ p.right
  left₂ := by
    rw [← SSet.δ_naturality_apply, p.left₂, map_pair,
      SSet.σ_naturality_apply]
    rfl
  left₁ := by
    rw [← SSet.δ_naturality_apply, p.left₁, SSet.σ_naturality_apply]
    rfl
  left₀ := by
    rw [← SSet.δ_naturality_apply, p.left₀, map_pair,
      SSet.σ_naturality_apply]
    rfl
  right₂ := by
    rw [← SSet.δ_naturality_apply, p.right₂, map_pair,
      SSet.σ_naturality_apply]
    rfl
  right₁ := by
    rw [← SSet.δ_naturality_apply, p.right₁, SSet.σ_naturality_apply]
    rfl
  right₀ := by
    rw [← SSet.δ_naturality_apply, p.right₀, map_pair,
      SSet.σ_naturality_apply]
    rfl

theorem map_comp (p : Triangles b) (F : EnrichedFunctor SSet C D)
    (G : EnrichedFunctor SSet D E) :
    p.map (F.comp SSet G) = (p.map F).map G := rfl

end Triangles

/-- β(2) and α(2), with the six actual simplicial faces of the two words. -/
def generatorTriangles : Triangles generators.{u} := by
  refine {
    left := (arrows high low 2).symm (show Arrow 2 .plus .minus from
      ⟨[2, 1, 3], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)
    right := (arrows low high 2).symm (show Arrow 2 .minus .plus from
      ⟨[1, 2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)
    left₂ := ?_, left₁ := ?_, left₀ := ?_, right₂ := ?_, right₁ := ?_, right₀ := ?_ }
  all_goals
    first | apply (arrows high low 1).injective | apply (arrows low high 1).injective
    apply Arrow.word_injective
    rw [SimplicialObject.δ, word_map, cut_coface, SimplicialObject.σ]
    try rw [word_comp]
    rw [arrows_map, Arrow.word_sigma]
    decide

/-- Every coherent adjunction determines these specific fillers over its restriction. -/
def triangles (F : EnrichedFunctor SSet Adj.{u} D) : Triangles (boundary F) :=
  generatorTriangles.map F

theorem triangles_post (F : EnrichedFunctor SSet Adj.{u} D) (G : EnrichedFunctor SSet D E) :
    triangles (F.comp SSet G) = (triangles F).map G :=
  generatorTriangles.map_comp F G

variable {K L : SSet.{u}} {φ : Adj.{u} → D}

/-- Keep the labels on both the boundary and the two specified 2-simplices. -/
def fixedTriangles (F : Fixed φ K) : Triangles (fixedBoundary F) := by
  obtain ⟨F, rfl⟩ := F
  exact triangles F

/-- The chosen triangles of an arbitrary simplicial family. -/
def familyTriangles (f : K ⟶ space φ) : Triangles (familyBoundary f) :=
  fixedTriangles (represent φ K f)

private theorem fixed_restrict (i : K ⟶ L) (F : Fixed φ L) :
    HEq (fixedTriangles (D := D) (φ := φ) (K := K)
      ⟨F.val.comp SSet (restrictPower i D), F.property⟩)
      ((fixedTriangles F).map (restrictPower i D)) := by
  obtain ⟨F, rfl⟩ := F
  exact heq_of_eq (triangles_post F (restrictPower i D))

/-- After identifying the boundaries, reparametrization gives the same chosen pair. -/
theorem familyTriangles_natural (i : K ⟶ L) (f : L ⟶ space φ) :
    (familyBoundary_natural i f ▸ familyTriangles (i ≫ f) :
      Triangles ((familyBoundary f).map (restrictPower i D))) =
        (familyTriangles f).map (restrictPower i D) := by
  apply eq_of_heq
  refine HEq.trans (eqRec_heq _ _) ?_
  unfold familyTriangles familyBoundary
  have e : represent φ K (i ≫ f) =
      (⟨(represent φ L f).val.comp SSet (restrictPower i D),
        (represent φ L f).property⟩ : Fixed φ K) :=
    Subtype.ext (represent_natural φ i f)
  rw [e]
  exact fixed_restrict i _

/-- A necessary condition for a prescribed family to be in the image. -/
theorem triangles_of_mem_range {b : Boundary (D := power K D) (φ high) (φ low)}
    (h : b ∈ Set.range (familyBoundary (K := K) (φ := φ))) : Nonempty (Triangles b) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨familyTriangles f⟩

end

end LeanFormalizations.WalkingAdjunction
