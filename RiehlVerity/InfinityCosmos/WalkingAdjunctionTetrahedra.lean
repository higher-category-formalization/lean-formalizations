module

public import RiehlVerity.InfinityCosmos.WalkingAdjunctionTriangles

/-!
# The two marked 3-arrows of a coherent adjunction

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Example 3.1.11, last diagram on p. 823. Both horns retain the same chosen
face μ. In particular the 123 faces are the two different halves of the
counit square. The construction also works in a powered target.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Opposite MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunction

open Quasicategories.RightMappingComparison Quasicategories.FixedFunctionMappingSpace

noncomputable section

variable {C D E : SCat.{u}} {x y : C} {b : Boundary x y}

/-- Two tetrahedra over specified triangles, with a single specified common face. -/
structure Tetrahedra (p : Triangles b) where
  ω : (y ⟶[SSet] y) _⦋3⦌
  τ : (y ⟶[SSet] y) _⦋3⦌
  μ : (y ⟶[SSet] y) _⦋2⦌
  ω₃ : (y ⟶[SSet] y).δ 3 ω = (eComp SSet y x y).app (op ⦋2⦌)
    (p.right, (x ⟶[SSet] y).σ 0 ((x ⟶[SSet] y).σ 0 b.left))
  ω₂ : (y ⟶[SSet] y).δ 2 ω = μ
  ω₁ : (y ⟶[SSet] y).δ 1 ω = (y ⟶[SSet] y).σ 0 b.ε.edge
  ω₀ : (y ⟶[SSet] y).δ 0 ω = (eComp SSet y y y).app (op ⦋2⦌)
    ((y ⟶[SSet] y).σ 1 b.ε.edge, (y ⟶[SSet] y).σ 0 b.ε.edge)
  τ₃ : (y ⟶[SSet] y).δ 3 τ = (eComp SSet y x y).app (op ⦋2⦌)
    ((y ⟶[SSet] x).σ 0 ((y ⟶[SSet] x).σ 0 b.right), p.left)
  τ₂ : (y ⟶[SSet] y).δ 2 τ = μ
  τ₁ : (y ⟶[SSet] y).δ 1 τ = (y ⟶[SSet] y).σ 0 b.ε.edge
  τ₀ : (y ⟶[SSet] y).δ 0 τ = (eComp SSet y y y).app (op ⦋2⦌)
    ((y ⟶[SSet] y).σ 0 b.ε.edge, (y ⟶[SSet] y).σ 1 b.ε.edge)

namespace Tetrahedra

variable {p : Triangles b}

private theorem map_pair (F : EnrichedFunctor SSet C D) {z : C}
    (a : (x ⟶[SSet] y) _⦋2⦌) (c : (y ⟶[SSet] z) _⦋2⦌) :
    (F.map x z).app (op ⦋2⦌) ((eComp SSet x y z).app (op ⦋2⦌) (a, c)) =
      (eComp SSet (F.obj x) (F.obj y) (F.obj z)).app (op ⦋2⦌)
        ((F.map x y).app (op ⦋2⦌) a, (F.map y z).app (op ⦋2⦌) c) :=
  let ac : ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] z)).obj (op ⦋2⦌) := (a, c)
  ConcreteCategory.congr_hom (congr_app (F.map_comp x y z) (op ⦋2⦌)) ac

/-- Transport both marked 3-simplices and their shared face by the given hom maps. -/
def map (q : Tetrahedra p) (F : EnrichedFunctor SSet C D) : Tetrahedra (p.map F) where
  ω := (F.map y y).app _ q.ω
  τ := (F.map y y).app _ q.τ
  μ := (F.map y y).app _ q.μ
  ω₃ := by
    rw [← SSet.δ_naturality_apply, q.ω₃, map_pair,
      SSet.σ_naturality_apply, SSet.σ_naturality_apply]
    rfl
  ω₂ := by
    rw [← SSet.δ_naturality_apply, q.ω₂]
  ω₁ := by
    rw [← SSet.δ_naturality_apply, q.ω₁, SSet.σ_naturality_apply]
    rfl
  ω₀ := by
    rw [← SSet.δ_naturality_apply, q.ω₀, map_pair,
      SSet.σ_naturality_apply, SSet.σ_naturality_apply]
    rfl
  τ₃ := by
    rw [← SSet.δ_naturality_apply, q.τ₃, map_pair,
      SSet.σ_naturality_apply, SSet.σ_naturality_apply]
    rfl
  τ₂ := by
    rw [← SSet.δ_naturality_apply, q.τ₂]
  τ₁ := by
    rw [← SSet.δ_naturality_apply, q.τ₁, SSet.σ_naturality_apply]
    rfl
  τ₀ := by
    rw [← SSet.δ_naturality_apply, q.τ₀, map_pair,
      SSet.σ_naturality_apply, SSet.σ_naturality_apply]
    rfl

theorem map_comp (q : Tetrahedra p) (F : EnrichedFunctor SSet C D)
    (G : EnrichedFunctor SSet D E) : q.map (F.comp SSet G) = (q.map F).map G := rfl

end Tetrahedra

/-- The words of the last display on p. 823, read from the codomain. -/
def generatorTetrahedra : Tetrahedra generatorTriangles.{u} := by
  refine {
    ω := (arrows low low 3).symm (show Arrow 3 .minus .minus from
      ⟨[3, 1, 2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)
    τ := (arrows low low 3).symm (show Arrow 3 .minus .minus from
      ⟨[2, 1, 3, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)
    μ := (arrows low low 2).symm (show Arrow 2 .minus .minus from
      ⟨[2, 1, 2, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)
    ω₃ := ?_, ω₂ := ?_, ω₁ := ?_, ω₀ := ?_, τ₃ := ?_, τ₂ := ?_, τ₁ := ?_, τ₀ := ?_ }
  all_goals
    apply (arrows low low 2).injective
    apply Arrow.word_injective
    rw [SimplicialObject.δ, word_map, cut_coface]
    try rw [word_comp]
    simp only [SimplicialObject.σ, arrows_map, Arrow.word_sigma]
    decide

/-- Restrict a coherent adjunction, keeping its specified triangles. -/
def tetrahedra (F : EnrichedFunctor SSet Adj.{u} D) : Tetrahedra (triangles F) :=
  generatorTetrahedra.map F

theorem tetrahedra_post (F : EnrichedFunctor SSet Adj.{u} D) (G : EnrichedFunctor SSet D E) :
    tetrahedra (F.comp SSet G) = (tetrahedra F).map G :=
  generatorTetrahedra.map_comp F G

variable {K L : SSet.{u}} {φ : Adj.{u} → D}

/-- Use the specified object function of a fixed-label enriched functor. -/
def fixedTetrahedra (F : Fixed φ K) : Tetrahedra (fixedTriangles F) := by
  obtain ⟨F, rfl⟩ := F
  exact tetrahedra F

/-- The three chosen simplices in the powered target. -/
def familyTetrahedra (f : K ⟶ space φ) : Tetrahedra (familyTriangles f) :=
  fixedTetrahedra (represent φ K f)

/-- Restriction to the boundary and both specified triangle fillers together. -/
def throughTriangles (f : K ⟶ space φ) :
    Σ b : Boundary (D := power K D) (φ high) (φ low), Triangles b :=
  ⟨familyBoundary f, familyTriangles f⟩

/-- Record the boundary, triangles and tetrahedra with their dependencies intact. -/
def throughTetrahedra (f : K ⟶ space φ) :
    Σ s : (Σ b : Boundary (D := power K D) (φ high) (φ low), Triangles b), Tetrahedra s.2 :=
  ⟨throughTriangles f, familyTetrahedra f⟩

private theorem fixed_natural (i : K ⟶ L) (F : Fixed φ L) :
    let G : Fixed φ K := ⟨F.val.comp SSet (restrictPower i D), F.property⟩
    (⟨⟨fixedBoundary G, fixedTriangles G⟩, fixedTetrahedra G⟩ :
      Σ s : (Σ b : Boundary (D := power K D) (φ high) (φ low), Triangles b), Tetrahedra s.2) =
    ⟨⟨(fixedBoundary F).map (restrictPower i D), (fixedTriangles F).map (restrictPower i D)⟩,
      (fixedTetrahedra F).map (restrictPower i D)⟩ := by
  obtain ⟨F, rfl⟩ := F
  rfl

/-- Simultaneous equality of the restrictions, including the choice of μ. -/
theorem throughTetrahedra_natural (i : K ⟶ L) (f : L ⟶ space φ) :
    throughTetrahedra (i ≫ f) =
      ⟨⟨(familyBoundary f).map (restrictPower i D), (familyTriangles f).map (restrictPower i D)⟩,
        (familyTetrahedra f).map (restrictPower i D)⟩ := by
  unfold throughTetrahedra throughTriangles familyTetrahedra familyTriangles familyBoundary
  have e : represent φ K (i ≫ f) =
      (⟨(represent φ L f).val.comp SSet (restrictPower i D),
        (represent φ L f).property⟩ : Fixed φ K) :=
    Subtype.ext (represent_natural φ i f)
  rw [e]
  exact fixed_natural i _

theorem throughTriangles_natural (i : K ⟶ L) (f : L ⟶ space φ) :
    throughTriangles (i ≫ f) =
      ⟨(familyBoundary f).map (restrictPower i D), (familyTriangles f).map (restrictPower i D)⟩ :=
  congrArg Sigma.fst (throughTetrahedra_natural i f)

/-- Any family in the image through triangles admits the pair over those very triangles. -/
theorem tetrahedra_of_mem_range
    {s : Σ b : Boundary (D := power K D) (φ high) (φ low), Triangles b}
    (h : s ∈ Set.range (throughTriangles (K := K) (φ := φ))) : Nonempty (Tetrahedra s.2) := by
  obtain ⟨f, rfl⟩ := h
  exact ⟨familyTetrahedra f⟩

end

end LeanFormalizations.WalkingAdjunction
