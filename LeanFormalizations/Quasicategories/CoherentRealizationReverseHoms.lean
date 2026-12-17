module

public import LeanFormalizations.Quasicategories.RightMappingCoherentWeightIso
public import Mathlib.CategoryTheory.Limits.Shapes.StrictInitial

/-!
# Reverse Homs in coherent realizations over a simplex

A simplex of a realized Hom projects to a path in the ordinal thickening,
so its source label cannot exceed its target label. This gives the reverse
block in the proof of
[HTT Proposition 3.2.2.10, p. 183](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=201).
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories
namespace CoherentWeight

open RightMappingComparison SSet SimplicialThickening

attribute [local instance] enrichedFunctorCategory

variable {R : SSet.{u} ⥤ SCat.{u}}
  (e : stdSimplex ⋙ R ≅ ordinals.{u}) (v : R ⋙ objects ≅ vertices)

/-- The standard-simplex comparison sends a realized vertex to its actual ordinal label. -/
theorem ordinalLabel_realizedVertex_stdSimplex {n : ℕ}
    (x : (Δ[n] : SSet.{u}) _⦋0⦌) :
    ((e.hom.app ⦋n⦌).obj (vertex R v x)).as.down = stdSimplex.obj₀Equiv x := by
  let k := stdSimplex.obj₀Equiv x
  let f := SimplexCategory.const ⦋0⦌ ⦋n⦌ k
  let a : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have ha : (stdSimplex.map f).app (op ⦋0⦌) a = x := by
    apply stdSimplex.obj₀Equiv.injective
    change k = stdSimplex.obj₀Equiv x
    rfl
  have h := congrArg (fun F : R.obj (Δ[0] : SSet.{u}) ⟶ ordinals.obj ⦋n⦌ ↦
    F.obj (vertex R v a)) (e.hom.naturality f)
  change (e.hom.app ⦋n⦌).obj ((R.map (stdSimplex.map f)).obj (vertex R v a)) =
    (ordinals.map f).obj ((e.hom.app ⦋0⦌).obj (vertex R v a)) at h
  rw [vertex_map R v, ha] at h
  rw [h]
  rfl

/-- A projection of a realized vertex reads the label of its underlying projected vertex. -/
theorem ordinalLabel_realizedVertex_map {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (x : X _⦋0⦌) :
    ((e.hom.app ⦋n⦌).obj ((R.map p).obj (vertex R v x))).as.down =
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x) := by
  rw [vertex_map R v]
  exact ordinalLabel_realizedVertex_stdSimplex e v _

include e

/-- Every simplex of a realized Hom has nondecreasing projected labels. -/
theorem projectedVertex_le_of_realizedHom {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    {x y : X _⦋0⦌} {d : SimplexCategoryᵒᵖ}
    (s : (realizedHom R v x y).obj d) :
    stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x) ≤
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y) := by
  let a : SimplicialThickening (ULift.{u} (Fin (n + 1))) :=
    (e.hom.app ⦋n⦌).obj ((R.map p).obj (vertex R v x))
  let b : SimplicialThickening (ULift.{u} (Fin (n + 1))) :=
    (e.hom.app ⦋n⦌).obj ((R.map p).obj (vertex R v y))
  let m : realizedHom R v x y ⟶ nerve (a ⟶ b) :=
    (R.map p).map (vertex R v x) (vertex R v y) ≫
      (e.hom.app ⦋n⦌).map ((R.map p).obj (vertex R v x)) ((R.map p).obj (vertex R v y))
  have hLift : a.as ≤ b.as := Path.le ((m.app d s).obj 0)
  have hn : a.as.down ≤ b.as.down := hLift
  dsimp only [a, b] at hn
  rwa [ordinalLabel_realizedVertex_map e v, ordinalLabel_realizedVertex_map e v] at hn

/-- Over a simplex, the realized Hom from a later vertex to an earlier vertex is initial. -/
noncomputable def isInitial_realizedHom_of_projectedVertex_lt {n : ℕ} {X : SSet.{u}}
    (p : X ⟶ Δ[n]) {x y : X _⦋0⦌}
    (h : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y) <
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x)) :
    IsInitial (realizedHom R v x y) :=
  SSet.isInitialOfNotNonempty (fun ⟨s⟩ ↦ h.not_ge
    (projectedVertex_le_of_realizedHom e v p s))

/-- A map over the same simplex induces an isomorphism on each reverse Hom.
The map is the actual enriched action on the two realized vertices. -/
theorem isIso_realizedHom_map_of_projectedVertex_lt {n : ℕ} {X Y : SSet.{u}}
    {p : X ⟶ Δ[n]} {q : Y ⟶ Δ[n]} (f : X ⟶ Y) (hf : f ≫ q = p)
    {x y : X _⦋0⦌}
    (h : stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) y) <
      stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) x)) :
    IsIso ((R.map f).map (vertex R v x) (vertex R v y)) := by
  have hq (z : X _⦋0⦌) : q.app (op ⦋0⦌) (f.app (op ⦋0⦌) z) = p.app (op ⦋0⦌) z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hf _) z
  have hY : IsInitial (realizedHom R v (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)) :=
    isInitial_realizedHom_of_projectedVertex_lt e v q (by simpa only [hq] using h)
  have hi : IsInitial ((R.map f).obj (vertex R v x) ⟶[SSet.{u}]
      (R.map f).obj (vertex R v y)) := by
    simpa only [vertex_map R v] using hY
  exact hi.isIso_to _

end CoherentWeight
end LeanFormalizations.Quasicategories
