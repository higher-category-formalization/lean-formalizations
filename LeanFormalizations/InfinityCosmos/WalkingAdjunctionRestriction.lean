module

public import LeanFormalizations.InfinityCosmos.EnrichedWalkingAdjunction
public import LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Restricting a coherent adjunction to its specified edges

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Example 3.1.11 and display (3.3.3). The display gives the identity signs verified
by the actual simplicial faces. The prose of the example interchanges them.

Evaluation in the powered target retains the whole family of edges.
The restriction alone imposes no triangle or higher extension hypothesis.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Opposite SimplexCategory MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunction

open Quasicategories.RightMappingComparison Quasicategories.FixedFunctionMappingSpace Sign

noncomputable section

variable {C D E : SCat.{u}}

/-- Arrows and specified edges before imposing any triangle equations.
The left adjoint goes from x to y. -/
structure Boundary (x y : D) where
  left : (x ⟶[SSet.{u}] y) _⦋0⦌
  right : (y ⟶[SSet.{u}] x) _⦋0⦌
  η : (x ⟶[SSet.{u}] x).Edge
    ((eId SSet x).app (op ⦋0⦌) PUnit.unit)
    ((eComp SSet x y x).app (op ⦋0⦌) (left, right))
  ε : (y ⟶[SSet.{u}] y).Edge
    ((eComp SSet y x y).app (op ⦋0⦌) (right, left))
    ((eId SSet y).app (op ⦋0⦌) PUnit.unit)

namespace Boundary

variable {x y : C}

private theorem id_map (F : EnrichedFunctor SSet C D) (a : C) :
    (F.map a a).app (op ⦋0⦌) ((eId SSet a).app (op ⦋0⦌) PUnit.unit) =
      (eId SSet (F.obj a)).app (op ⦋0⦌) PUnit.unit :=
  ConcreteCategory.congr_hom (congr_app (F.map_id a) (op ⦋0⦌)) PUnit.unit

private theorem loop_map (F : EnrichedFunctor SSet C D)
    (a : (x ⟶[SSet] y) _⦋0⦌) (b : (y ⟶[SSet] x) _⦋0⦌) :
    (F.map x x).app (op ⦋0⦌) ((eComp SSet x y x).app (op ⦋0⦌) (a, b)) =
      (eComp SSet (F.obj x) (F.obj y) (F.obj x)).app (op ⦋0⦌)
        ((F.map x y).app (op ⦋0⦌) a, (F.map y x).app (op ⦋0⦌) b) :=
  let ab : ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] x)).obj (op ⦋0⦌) := (a, b)
  ConcreteCategory.congr_hom (congr_app (F.map_comp x y x) (op ⦋0⦌)) ab

/-- Apply a target functor to the original representatives. -/
def map (b : Boundary x y) (F : EnrichedFunctor SSet C D) :
    Boundary (D := D) (F.obj x) (F.obj y) where
  left := (F.map x y).app _ b.left
  right := (F.map y x).app _ b.right
  η := (b.η.map (F.map x x)).ofEq
    (by exact id_map F x) (by exact loop_map F b.left b.right)
  ε := (b.ε.map (F.map y y)).ofEq
    (by exact loop_map F b.right b.left) (by exact id_map F y)

theorem map_comp (b : Boundary x y) (F : EnrichedFunctor SSet C D)
    (G : EnrichedFunctor SSet D E) :
    b.map (F.comp SSet G) = (b.map F).map G := rfl

end Boundary

abbrev high : Adj.{u} := objects.symm plus
abbrev low : Adj.{u} := objects.symm minus

theorem cut_coface {n : ℕ} (i : Fin (n + 2)) : Interval.cut (δ i) = i.predAbove :=
  funext fun j ↦ congr_toOrderHom_apply (Interval.ir_δ i) j

/-- The two 0-arrows and the two 1-arrows in Example 3.1.11. -/
def generators : Boundary (D := Adj.{u}) high low where
  left := (arrows high low 0).symm (show Arrow 0 plus minus from
    ⟨[1], by simp [Alternates, turn, level], rfl⟩)
  right := (arrows low high 0).symm (show Arrow 0 minus plus from
    ⟨[0], by simp [Alternates, turn, level], rfl⟩)
  η := by
    refine SSet.Edge.mk ((arrows high high 1).symm (show Arrow 1 plus plus from
      ⟨[1, 2], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)) ?_ ?_
    all_goals
      apply (arrows high high 0).injective
      apply Arrow.word_injective
      rw [SimplicialObject.δ, word_map, cut_coface]
      decide
  ε := by
    refine SSet.Edge.mk ((arrows low low 1).symm (show Arrow 1 minus minus from
      ⟨[1, 0], by simp [Alternates, turn, WalkingAdjunction.flip, level], rfl⟩)) ?_ ?_
    all_goals
      apply (arrows low low 0).injective
      apply Arrow.word_injective
      rw [SimplicialObject.δ, word_map, cut_coface]
      decide

/-- Evaluate the four marked simplices without passing to homotopy classes. -/
def boundary (F : EnrichedFunctor SSet Adj.{u} D) :
    Boundary (D := D) (F.obj high) (F.obj low) := generators.map F

theorem boundary_post (F : EnrichedFunctor SSet Adj.{u} D) (G : EnrichedFunctor SSet D E) :
    boundary (F.comp SSet G) = (boundary F).map G :=
  generators.map_comp F G

variable {K L : SSet.{u}} {φ : Adj.{u} → D}

/-- The labels are fixed even if the two objects coincide. -/
def fixedBoundary (F : Fixed φ K) :
    Boundary (D := power K D) (φ high) (φ low) :=
  F.property ▸ boundary F.val

theorem fixedBoundary_restrict (i : K ⟶ L) (F : Fixed φ L) :
    fixedBoundary (D := D) (φ := φ) (K := K)
      ⟨F.val.comp SSet (restrictPower i D), F.property⟩ =
        (fixedBoundary F).map (restrictPower i D) := by
  obtain ⟨F, rfl⟩ := F
  exact boundary_post F (restrictPower i D)

/-- Restriction on every parameter space via the fixed-label representation. -/
def familyBoundary (f : K ⟶ space φ) :
    Boundary (D := power K D) (φ high) (φ low) :=
  fixedBoundary (represent φ K f)

theorem familyBoundary_natural (i : K ⟶ L) (f : L ⟶ space φ) :
    familyBoundary (i ≫ f) = (familyBoundary f).map (restrictPower i D) := by
  unfold familyBoundary
  rw [← fixedBoundary_restrict]
  exact congrArg fixedBoundary (Subtype.ext (represent_natural φ i f))

private def onLoop (F : Fixed φ K) (x : Adj.{u}) :
    (x ⟶[SSet] x) ⟶ (ihom K).obj (φ x ⟶[SSet] φ x) :=
  homMap (B := power K D) F.val (congrFun F.property x) (congrFun F.property x)

private theorem onLoop_apply (f : K ⟶ space φ) (x : Adj.{u})
    (a : (x ⟶[SSet] x) _⦋1⦌) {d : SimplexCategoryᵒᵖ} (q : op ⦋1⦌ ⟶ d) (k : K.obj d) :
    atParam ((onLoop (represent φ K f) x).app _ a) q k =
      ((f.app d k).hom x x).app d (𝟙 d) ((x ⟶[SSet] x).map q a) := by
  let h := onLoop (represent φ K f) x
  let p : (K ⊗ (x ⟶[SSet] x)).obj d := (k, (x ⟶[SSet] x).map q a)
  have e := ConcreteCategory.congr_hom (congr_app (represent_onHom φ f x x) d) p
  change atParam (h.app d ((x ⟶[SSet] x).map q a)) (𝟙 d) k = _ at e
  rw [h.naturality_apply] at e
  change atParam (h.app _ a) (q ≫ 𝟙 d) k = _ at e
  rw [Category.comp_id] at e
  exact e

private theorem fixed_unit (F : Fixed φ K) :
    (fixedBoundary F).η.edge = (onLoop F high).app _ generators.η.edge := by
  obtain ⟨F, rfl⟩ := F
  rfl

private theorem fixed_counit (F : Fixed φ K) :
    (fixedBoundary F).ε.edge = (onLoop F low).app _ generators.ε.edge := by
  obtain ⟨F, rfl⟩ := F
  rfl

/-- At any parameter simplex the unit is the image of the marked 1-simplex,
including its pullbacks along all simplicial operators. -/
theorem familyBoundary_unit (f : K ⟶ space φ) {d : SimplexCategoryᵒᵖ}
    (q : op ⦋1⦌ ⟶ d) (k : K.obj d) :
    atParam (familyBoundary f).η.edge q k =
      ((f.app d k).hom high high).app d (𝟙 d)
        ((high ⟶[SSet.{u}] high).map q generators.η.edge) := by
  rw [familyBoundary, fixed_unit]
  exact onLoop_apply f high generators.η.edge q k

/-- The counit uses the same parameter, with the opposite pair of endpoints. -/
theorem familyBoundary_counit (f : K ⟶ space φ) {d : SimplexCategoryᵒᵖ}
    (q : op ⦋1⦌ ⟶ d) (k : K.obj d) :
    atParam (familyBoundary f).ε.edge q k =
      ((f.app d k).hom low low).app d (𝟙 d)
        ((low ⟶[SSet.{u}] low).map q generators.ε.edge) := by
  rw [familyBoundary, fixed_counit]
  exact onLoop_apply f low generators.ε.edge q k

end

end LeanFormalizations.WalkingAdjunction
