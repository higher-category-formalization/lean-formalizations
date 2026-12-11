module

public import LeanFormalizations.Quasicategories.RightMappingSpaces

/-!
# Right mapping simplicial sets of standard simplices

The right mapping-space description of HTT §1.2.2 represents a simplex
by a map out of the join of a standard simplex with a point. In a
standard simplex target, the prefix and final point determine the whole
ordinal map. An edge between the two vertices supplies a vertex of this
degreewise subsingleton simplicial set. In particular, the right mapping
simplicial set from the first to the last vertex of the walking arrow is
terminal, as used in the base-change step of HTT Proposition 2.4.4.2.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Each degree of a right mapping simplicial set in a standard simplex
has at most one simplex. -/
theorem subsingleton_rightMappingSpace_stdSimplex {n : ℕ}
    (x y : (Δ[n] : SSet.{u}) _⦋0⦌) (m : ℕ) :
    Subsingleton ((rightMappingSpace x y) _⦋m⦌) := by
  constructor
  intro a b
  apply SSet.yonedaEquiv.symm.injective
  let F := rightMappingSpaceHomEquiv (Δ[m] : SSet.{u}) x y
  apply F.injective
  apply Subtype.ext
  let f := F (SSet.yonedaEquiv.symm a)
  let g := F (SSet.yonedaEquiv.symm b)
  let e := simplicialJoinStdIso.{u} m 0
  let α := SSet.stdSimplex.fullyFaithful.preimage (e.inv ≫ f.val)
  let β := SSet.stdSimplex.fullyFaithful.preimage (e.inv ≫ g.val)
  have hα : SSet.stdSimplex.map α = e.inv ≫ f.val :=
    SSet.stdSimplex.fullyFaithful.map_preimage _
  have hβ : SSet.stdSimplex.map β = e.inv ≫ g.val :=
    SSet.stdSimplex.fullyFaithful.map_preimage _
  change f.val = g.val
  apply (cancel_epi e.inv).1
  rw [← hα, ← hβ]
  apply congrArg SSet.stdSimplex.map
  apply AugmentedSimplexCategory.tensorObj_hom_ext
    (x := WithInitial.of ⦋m⦌) (y := WithInitial.of ⦋0⦌) (z := WithInitial.of ⦋n⦌) α β
  · change AugmentedSimplexCategory.inl' ⦋m⦌ ⦋0⦌ ≫ α =
      AugmentedSimplexCategory.inl' ⦋m⦌ ⦋0⦌ ≫ β
    apply SSet.stdSimplex.map_injective
    rw [Functor.map_comp, Functor.map_comp, hα, hβ, ← simplicialJoinStdIso_inl]
    change (simplicialJoinInl Δ[m] Δ[0] ≫ e.hom) ≫ e.inv ≫ f.val =
      (simplicialJoinInl Δ[m] Δ[0] ≫ e.hom) ≫ e.inv ≫ g.val
    simp only [Category.assoc, Iso.hom_inv_id_assoc, f.property.1, g.property.1]
  · change AugmentedSimplexCategory.inr' ⦋m⦌ ⦋0⦌ ≫ α =
      AugmentedSimplexCategory.inr' ⦋m⦌ ⦋0⦌ ≫ β
    apply SSet.stdSimplex.map_injective
    rw [Functor.map_comp, Functor.map_comp, hα, hβ, ← simplicialJoinStdIso_inr]
    change (simplicialJoinInr Δ[m] Δ[0] ≫ e.hom) ≫ e.inv ≫ f.val =
      (simplicialJoinInr Δ[m] Δ[0] ≫ e.hom) ≫ e.inv ≫ g.val
    simp only [Category.assoc, Iso.hom_inv_id_assoc, f.property.2, g.property.2]

/-- The right mapping simplicial set of a standard simplex has a vertex
exactly when the source index is less than or equal to the target index. -/
theorem nonempty_rightMappingSpace_stdSimplex_vertices_iff {n : ℕ} (i j : Fin (n + 1)) :
    Nonempty ((rightMappingSpace
      (SSet.stdSimplex.obj₀Equiv.{u}.symm i) (SSet.stdSimplex.obj₀Equiv.symm j)) _⦋0⦌) ↔ i ≤ j := by
  let x := SSet.stdSimplex.obj₀Equiv.{u}.symm i
  let y := SSet.stdSimplex.obj₀Equiv.{u}.symm j
  constructor
  · rintro ⟨v⟩
    let e := rightMappingSpaceVertexEquiv x y v
    have h₀ : e.edge (0 : Fin 2) = i :=
      congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) e.src_eq
    have h₁ : e.edge (1 : Fin 2) = j :=
      congrArg (fun z : (Δ[n] : SSet.{u}) _⦋0⦌ ↦ z 0) e.tgt_eq
    rw [← h₀, ← h₁]
    exact SSet.stdSimplex.monotone_apply e.edge (by decide)
  · intro h
    let edge : (Δ[n] : SSet.{u}).Edge x y :=
      SSet.Edge.mk (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe i j h))
        (by apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl)
        (by apply SSet.stdSimplex.ext; intro k; fin_cases k; rfl)
    exact ⟨(rightMappingSpaceVertexEquiv x y).symm edge⟩

/-- Between an ordered pair of vertices of a standard simplex, the actual
right mapping simplicial set is terminal. -/
noncomputable def isTerminal_rightMappingSpace_stdSimplex {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    IsTerminal (rightMappingSpace
      (SSet.stdSimplex.obj₀Equiv.{u}.symm i) (SSet.stdSimplex.obj₀Equiv.symm j)) := by
  let v := ((nonempty_rightMappingSpace_stdSimplex_vertices_iff.{u} i j).mpr h).some
  refine IsTerminal.ofUniqueHom (fun _ ↦ SSet.const v) (fun T f ↦ ?_)
  ext d z
  obtain ⟨⟨m⟩⟩ := d
  exact (subsingleton_rightMappingSpace_stdSimplex _ _ m).elim _ _

end LeanFormalizations.Quasicategories
