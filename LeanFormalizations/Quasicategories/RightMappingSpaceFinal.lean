module

public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Right mapping simplicial sets into final vertices

A map of a boundary into the right mapping simplicial set extends by
adding the source simplex to its join with the target point. This gives
an ambient boundary diagram to which the final-vertex condition applies.
The terminal map of the right mapping simplicial set consequently lifts
against the generating boundary inclusions. See Lurie, *Higher Topos
Theory*, Proposition 1.2.12.4 and Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Definition 1.7.7.
-/

public section

open CategoryTheory Limits Opposite MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem suffixPointJoin_lastVertex (n : ℕ) :
    simplicialJoinInr (Δ[n + 1] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso (n + 1) 0).hom =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last (n + 2))) := by
  rw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro k
  change ((AugmentedSimplexCategory.inr' ⦋n + 1⦌ ⦋0⦌).toOrderHom) k = Fin.last (n + 2)
  rw [AugmentedSimplexCategory.inr'_eval]
  apply Fin.ext
  simp

private theorem suffixPointJoinBoundary_lastVertex (n : ℕ) :
    simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ suffixPointJoinBoundaryToBoundary n =
      SSet.const (boundaryLastVertex (n + 1)) := by
  apply (cancel_mono (SSet.boundary (n + 2)).ι).1
  rw [Category.assoc, suffixPointJoinBoundaryToBoundary_ι, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp, suffixPointJoin_lastVertex, SSet.const_comp]
  rfl

private theorem rightMappingSpace_positiveBoundaryFilling_of_isFinal {X : SSet.{u}} (x y : X _⦋0⦌)
    (hy : IsFinal X y) (n : ℕ)
    (f : (∂Δ[n + 1] : SSet.{u}) ⟶ rightMappingSpace x y) :
    ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ rightMappingSpace x y,
      (SSet.boundary (n + 1)).ι ≫ g = f := by
  let H := (∂Δ[n + 1] : SSet.{u})
  let D := (Δ[n + 1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let ι : H ⟶ D := (SSet.boundary (n + 1)).ι
  let J := simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P)
  let e := simplicialJoinStdIso.{u} (n + 1) 0
  let p := suffixPointJoinBoundary_isPushout.{u} n
  let fJ := rightMappingSpaceHomEquiv H x y f
  have agree : simplicialJoinInl H P ≫ fJ.val = ι ≫ (SSet.const x : D ⟶ X) :=
    fJ.property.1.trans (SSet.comp_const ι x).symm
  let s := p.desc fJ.val (SSet.const x) agree
  have hp : (SSet.const (boundaryLastVertex (n + 1)) : P ⟶ _) ≫ s = SSet.const y := by
    rw [← suffixPointJoinBoundary_lastVertex, Category.assoc, p.inl_desc]
    exact fJ.property.2
  have hv : s.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    exact hp
  obtain ⟨fill, hfill⟩ := hy (n + 1) s hv
  have baseFill : simplicialJoinInl D P ≫ (e.hom ≫ fill) = SSet.const x := by
    rw [← Category.assoc, suffixPointJoinStdIso_base, ← suffixPointJoinBaseToBoundary_ι n,
      Category.assoc, hfill]
    exact p.inr_desc _ _ _
  have joinFill : J ≫ (e.hom ≫ fill) = fJ.val := by
    rw [← Category.assoc]
    change (_ ≫ _) ≫ fill = _
    rw [← suffixPointJoinBoundaryToBoundary_ι n, Category.assoc, hfill]
    exact p.inl_desc _ _ _
  have targetFill : simplicialJoinInr D P ≫ (e.hom ≫ fill) = SSet.const y := by
    have h := simplicialJoinInr_naturality ι (𝟙 P)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, joinFill]
    exact fJ.property.2
  let gJ : { k : simplicialJoin D P ⟶ X //
      simplicialJoinInl D P ≫ k = SSet.const x ∧ simplicialJoinInr D P ≫ k = SSet.const y } :=
    ⟨e.hom ≫ fill, baseFill, targetFill⟩
  let g := (rightMappingSpaceHomEquiv D x y).symm gJ
  refine ⟨g, (rightMappingSpaceHomEquiv H x y).injective (Subtype.ext ?_)⟩
  rw [rightMappingSpaceHomEquiv_naturality]
  change J ≫ (rightMappingSpaceHomEquiv D x y g).val = fJ.val
  rw [(rightMappingSpaceHomEquiv D x y).apply_symm_apply gJ]
  exact joinFill

/-- Maps from any standard boundary into the right mapping simplicial set
toward a final vertex extend over the simplex. -/
theorem rightMappingSpace_boundaryFilling_of_isFinal {X : SSet.{u}} (x y : X _⦋0⦌) (hy : IsFinal X y) (n : ℕ)
    (f : (∂Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y) :
    ∃ g : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y, (SSet.boundary n).ι ≫ g = f := by
  cases n with
  | zero =>
    obtain ⟨e, he₁, he₀⟩ := IsFinal.exists_hom hy x
    let v := (rightMappingSpaceVertexEquiv x y).symm (SSet.Edge.mk e he₁ he₀)
    have h : CategoryTheory.Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [SSet.boundary_zero]
      exact SSet.Subcomplex.isInitialBot
    exact ⟨SSet.const v, h.hom_ext _ _⟩
  | succ n => exact rightMappingSpace_positiveBoundaryFilling_of_isFinal x y hy n f

/-- The terminal map of the right mapping simplicial set toward a final
vertex has the right lifting property against every boundary inclusion. -/
theorem rightMappingSpace_terminal_rlp_of_isFinal {X : SSet.{u}} (x y : X _⦋0⦌)
    (hy : IsFinal X y) :
    SSet.modelCategoryQuillen.I.rlp (terminal.from (rightMappingSpace x y)) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f k} _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := rightMappingSpace_boundaryFilling_of_isFinal x y hy n f
  exact CommSq.HasLift.mk' ⟨g, hg, Subsingleton.elim _ _⟩

end LeanFormalizations.Quasicategories
