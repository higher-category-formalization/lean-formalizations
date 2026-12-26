module

public import LeanFormalizations.Quasicategories.ArrowHomotopyFull
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Three prescribed edges in a family of quasicategorical triangles

Let `T` be any simplicial set and `Q` a quasicategory. The ordered coordinates
`i ≤ j` have sides `i = 0` (coface 2), `j = 1` (coface 0), and the diagonal
(coface 1). A filler must restrict to the three **specified** maps, not just to
some representatives of their homotopy classes. Compatibility at the three
corners is necessary but is not the existence criterion: the composition
equation must hold in the actual homotopy category of the internal hom.

This uses Mathlib's simplicial Yoneda equivalence, closed cartesian structure,
and quasicategory structure on the internal hom, and the shared library's
`ArrowHomotopyComparison.compStruct_of_homMk_comp_eq`. It neither derives a
witness from the objectwise equation alone nor asserts uniqueness.
-/
@[expose] public section
open CategoryTheory MonoidalCategory MonoidalClosed SSet
open scoped Simplicial
open SSet.HomotopyCategory (homMk)
universe u
namespace LeanFormalizations.Quasicategories.OrderedFamilyTriangle
noncomputable section
variable {T Q : SSet.{u}}
/-- Internal functor simplicial set of the parameter into the target. -/
abbrev V (T Q : SSet.{u}) := (ihom T).obj Q

/-- Exact product family representing a simplex of the internal hom. -/
def family {n : ℕ} : (V T Q) _⦋n⦌ ≃ (T ⊗ Δ[n] ⟶ Q) :=
  yonedaEquiv.symm.trans (Closed.adj.homEquiv _ _).symm

/-- A face of the curried simplex is precomposition by the original full face. -/
theorem face {n : ℕ} (s : (V T Q) _⦋n+1⦌) (i : Fin (n+2)) :
    (T ◁ stdSimplex.δ i) ≫ family s = family ((V T Q).δ i s) := by
  change _ ≫ uncurry _ = uncurry _
  rw [← uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm]

/-- The three pairs of incident faces agree strictly over the respective
vertices `w`, `x` and `y`, independently of the existence of a filler. -/
theorem corner_overlaps {w x y : (V T Q) _⦋0⦌}
    (t : (V T Q).Edge w x) (e : (V T Q).Edge x y) (c : (V T Q).Edge w y) :
    ((T ◁ stdSimplex.δ 1) ≫ family t.edge = family w ∧
     (T ◁ stdSimplex.δ 1) ≫ family c.edge = family w) ∧
    ((T ◁ stdSimplex.δ 0) ≫ family t.edge = family x ∧
     (T ◁ stdSimplex.δ 1) ≫ family e.edge = family x) ∧
    ((T ◁ stdSimplex.δ 0) ≫ family e.edge = family y ∧
     (T ◁ stdSimplex.δ 0) ≫ family c.edge = family y) := by
  simp only [face, Edge.src_eq, Edge.tgt_eq, and_self]

/-- Exact necessary and sufficient global condition on the three given
`T`-families; no replacement of the long edge is permitted. -/
theorem exists_filler_iff [Q.Quasicategory] {w x y : (V T Q) _⦋0⦌}
    (t : (V T Q).Edge w x) (e : (V T Q).Edge x y) (c : (V T Q).Edge w y) :
    (∃ z : T ⊗ Δ[2] ⟶ Q,
      (T ◁ stdSimplex.δ 2) ≫ z = family t.edge ∧
      (T ◁ stdSimplex.δ 0) ≫ z = family e.edge ∧
      (T ◁ stdSimplex.δ 1) ≫ z = family c.edge) ↔
      homMk t ≫ homMk e = homMk c := by
  constructor
  · rintro ⟨z, ht, he, hc⟩
    let s := family.symm z
    have hs : family s = z := family.apply_symm_apply z
    have h (i : Fin 3) : family ((V T Q).δ i s) = (T ◁ stdSimplex.δ i) ≫ z := by
      rw [← face, hs]
    exact HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk s
      (family.injective ((h 2).trans ht))
      (family.injective ((h 0).trans he))
      (family.injective ((h 1).trans hc)))
  · intro h
    obtain ⟨s⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq h
    exact ⟨family s.simplex, (face _ 2).trans (congrArg family s.d₂),
      (face _ 0).trans (congrArg family s.d₀), (face _ 1).trans (congrArg family s.d₁)⟩

/-- Each of the three face evaluations commutes with arbitrary parameter change. -/
theorem reindex_face {S : SSet.{u}} (u : S ⟶ T) (z : T ⊗ Δ[2] ⟶ Q) (i : Fin 3) :
    (S ◁ stdSimplex.δ i) ≫ (u ▷ Δ[2]) ≫ z =
    (u ▷ Δ[1]) ≫ (T ◁ stdSimplex.δ i) ≫ z :=
  whisker_exchange_assoc _ _ _

end
end LeanFormalizations.Quasicategories.OrderedFamilyTriangle
