module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory

/-!
# Literal composition triangles and Joyal's coherence lemma

Cisinski 1.6.2 and 1.6.4, 30 July 2026, printed pp. 22–23.
The stock 2-truncated quasicategory fills the two inner 3-horn boundaries
on the six prescribed edges. The comparison with an actual triangular
boundary uses the original three face maps, not a homotopy class.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Given an actual boundary map with its three typed edges, a composition
structure is exactly a filler of that boundary. No fibrancy hypothesis. -/
theorem literalTriangle_extension_iff {X : SSet.{u}}
    {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : X.Edge x₀ x₁}
    {e₁₂ : X.Edge x₁ x₂} {e₀₂ : X.Edge x₀ x₂}
    (b : (∂Δ[2] : SSet.{u}) ⟶ X)
    (h₂ : yonedaEquiv (boundary.ι 2 ≫ b) = e₀₁.edge)
    (h₀ : yonedaEquiv (boundary.ι 0 ≫ b) = e₁₂.edge)
    (h₁ : yonedaEquiv (boundary.ι 1 ≫ b) = e₀₂.edge) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) ↔
      ∃ t : (Δ[2] : SSet.{u}) ⟶ X, ∂Δ[2].ι ≫ t = b := by
  constructor
  · rintro ⟨t⟩
    refine ⟨yonedaEquiv.symm t.simplex, ?_⟩
    apply boundary.hom_ext
    intro i
    rw [boundary.ι_ι_assoc]
    apply yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    fin_cases i
    · exact t.d₀.trans h₀.symm
    · exact t.d₁.trans h₁.symm
    · exact t.d₂.trans h₂.symm
  · rintro ⟨t, ht⟩
    refine ⟨Edge.CompStruct.mk (yonedaEquiv t) ?_ ?_ ?_⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, ht]
      exact h₂
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, ht]
      exact h₀
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← boundary.ι_ι, Category.assoc, ht]
      exact h₁

/-- Cisinski 1.6.2. For the six fixed edges of a tetrahedron,
commutativity of faces 0 and 3 makes the two remaining triangle-filler
propositions equivalent. No filling of the full tetrahedron assumed. -/
theorem tetrahedral_commute_iff {Q : SSet.{u}} [Q.Quasicategory]
    {x₀ x₁ x₂ x₃ : Q _⦋0⦌}
    {e₀₁ : Q.Edge x₀ x₁} {e₁₂ : Q.Edge x₁ x₂} {e₂₃ : Q.Edge x₂ x₃}
    {e₀₂ : Q.Edge x₀ x₂} {e₁₃ : Q.Edge x₁ x₃} {e₀₃ : Q.Edge x₀ x₃}
    (t₃ : Edge.CompStruct e₀₁ e₁₂ e₀₂) (t₀ : Edge.CompStruct e₁₂ e₂₃ e₁₃) :
    Nonempty (Edge.CompStruct e₀₂ e₂₃ e₀₃) ↔
      Nonempty (Edge.CompStruct e₀₁ e₁₃ e₀₃) := by
  constructor
  · rintro ⟨t₁⟩
    obtain ⟨t₂⟩ := Truncated.Quasicategory₂.fill32
      t₃.toTruncated t₀.toTruncated t₁.toTruncated
    exact ⟨Edge.CompStruct.ofTruncated t₂⟩
  · rintro ⟨t₂⟩
    obtain ⟨t₁⟩ := Truncated.Quasicategory₂.fill31
      t₃.toTruncated t₀.toTruncated t₂.toTruncated
    exact ⟨Edge.CompStruct.ofTruncated t₁⟩

/-- The first of Cisinski's four relations is the actual triangle with
identity source leg; it is an equivalence relation. -/
theorem prescribedSourceIdentityHomotopy_equivalence (Q : SSet.{u}) [Q.Quasicategory]
    (x y : Q _⦋0⦌) :
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    exact ⟨Edge.CompStruct.idComp f⟩
  · intro f g h
    change Truncated.HomotopicR f.toTruncated g.toTruncated at h
    exact Truncated.HomotopicR.symm h
  · intro f g h hfg hgh
    change Truncated.HomotopicR f.toTruncated g.toTruncated at hfg
    change Truncated.HomotopicR g.toTruncated h.toTruncated at hgh
    exact Truncated.HomotopicR.trans hfg hgh

/-- Cisinski 1.6.4: the four actual identity-leg triangle propositions
coincide, with the orientation of the identity leg retained. -/
theorem prescribedIdentityHomotopy_relations {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (f g : Q.Edge x y) :
    (Nonempty (Edge.CompStruct (Edge.id x) f g) ↔
      Nonempty (Edge.CompStruct f (Edge.id y) g)) ∧
    (Nonempty (Edge.CompStruct (Edge.id x) f g) ↔
      Nonempty (Edge.CompStruct (Edge.id x) g f)) ∧
    (Nonempty (Edge.CompStruct (Edge.id x) f g) ↔
      Nonempty (Edge.CompStruct g (Edge.id y) f)) := by
  have hLR (a b : Q.Edge x y) :
      Nonempty (Edge.CompStruct (Edge.id x) a b) ↔
        Nonempty (Edge.CompStruct a (Edge.id y) b) :=
    (Truncated.homotopicL_iff_homotopicR
      (f := a.toTruncated) (g := b.toTruncated)).symm
  have hv := prescribedSourceIdentityHomotopy_equivalence Q x y
  have hs : Nonempty (Edge.CompStruct (Edge.id x) f g) ↔
      Nonempty (Edge.CompStruct (Edge.id x) g f) := ⟨hv.symm, hv.symm⟩
  exact ⟨hLR f g, hs, hs.trans (hLR g f)⟩

/-- All four original relations are equivalence relations, by their actual
pointwise logical equivalence. -/
theorem prescribedIdentityHomotopy_all_equivalence (Q : SSet.{u}) [Q.Quasicategory]
    (x y : Q _⦋0⦌) :
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) ∧
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct f (Edge.id y) g)) ∧
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) g f)) ∧
    Equivalence (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct g (Edge.id y) f)) := by
  have h := prescribedSourceIdentityHomotopy_equivalence Q x y
  have h₂ : (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) =
      (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct f (Edge.id y) g)) :=
    funext fun f ↦ funext fun g ↦ propext (prescribedIdentityHomotopy_relations f g).1
  have h₃ : (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) =
      (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) g f)) :=
    funext fun f ↦ funext fun g ↦ propext (prescribedIdentityHomotopy_relations f g).2.1
  have h₄ : (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct (Edge.id x) f g)) =
      (fun f g : Q.Edge x y ↦ Nonempty (Edge.CompStruct g (Edge.id y) f)) :=
    funext fun f ↦ funext fun g ↦ propext (prescribedIdentityHomotopy_relations f g).2.2
  exact ⟨h, h₂ ▸ h, h₃ ▸ h, h₄ ▸ h⟩

end LeanFormalizations.Quasicategories
