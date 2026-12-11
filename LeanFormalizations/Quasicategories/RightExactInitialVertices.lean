module

public import LeanFormalizations.Quasicategories.RightExactInitialMappingSpaces

import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-!
# Right exact maps preserve initial vertices

The terminal maps of the right mapping spaces detect initiality, giving a
right mapping-space form of the dual criterion in HTT Proposition 1.2.12.4
and Remark 1.2.12.6. A boundary with the specified first vertex gives a
lifting square in the overcategory of its last vertex. The fiber over the
first vertex is the corresponding right mapping space. Its contractible Kan
condition supplies the boundary lift. Applying the mapping-space step proves
HTT Lemma 5.3.2.7.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

private theorem boundaryOne_firstVertex_eq :
    yonedaEquiv (boundary.ι.{u} (1 : Fin 2)) = boundaryFirstVertex 0 := by
  apply Subtype.ext
  change (boundary 1).ι.app (op ⦋0⦌) (yonedaEquiv (boundary.ι (1 : Fin 2))) = _
  rw [← yonedaEquiv_comp, boundary.ι_ι, stdSimplex.δ_one_eq_const, yonedaEquiv_const]
  rfl

private theorem boundaryOne_lastVertex_eq :
    yonedaEquiv (boundary.ι.{u} (0 : Fin 2)) = boundaryLastVertex 0 := by
  apply Subtype.ext
  change (boundary 1).ι.app (op ⦋0⦌) (yonedaEquiv (boundary.ι (0 : Fin 2))) = _
  rw [← yonedaEquiv_comp, boundary.ι_ι, stdSimplex.δ_zero_eq_const, yonedaEquiv_const]
  rfl

private theorem oneBoundaryFill {X : SSet.{u}} {x : X _⦋0⦌}
    (h : ∀ y : X _⦋0⦌, (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace x y)))
    (f : (∂Δ[1] : SSet.{u}) ⟶ X) (hf : f.app (op ⦋0⦌) (boundaryFirstVertex 0) = x) :
    ∃ g : (Δ[1] : SSet.{u}) ⟶ X, (boundary 1).ι ≫ g = f := by
  let y := f.app (op ⦋0⦌) (boundaryLastVertex 0)
  let M := rightMappingSpace x y
  have h0 : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let sq : CommSq (h0.to M) (boundary 0).ι (terminal.from M) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := ((h y (boundary 0).ι inferInstance).sq_hasLift sq).exists_lift
  let e := rightMappingSpaceVertexEquiv x y (yonedaEquiv l.l)
  refine ⟨yonedaEquiv.symm e.edge, boundary.hom_ext ?_⟩
  intro j
  apply yonedaEquiv.injective
  rw [← Category.assoc, boundary.ι_ι, yonedaEquiv_comp (boundary.ι j) f]
  fin_cases j
  · change yonedaEquiv (stdSimplex.δ 0 ≫ yonedaEquiv.symm e.edge) =
      f.app (op ⦋0⦌) (yonedaEquiv (boundary.ι 0))
    rw [e.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply, boundaryOne_lastVertex_eq]
  · change yonedaEquiv (stdSimplex.δ 1 ≫ yonedaEquiv.symm e.edge) =
      f.app (op ⦋0⦌) (yonedaEquiv (boundary.ι 1))
    rw [e.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply, boundaryOne_firstVertex_eq, hf]

private theorem suffixBoundary_apex (n : ℕ) :
    simplicialJoinInr (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫ suffixPointJoinBoundaryToBoundary n =
      SSet.const (boundaryLastVertex (n + 1)) := by
  apply (cancel_mono (boundary (n + 2)).ι).1
  rw [Category.assoc, suffixPointJoinBoundaryToBoundary_ι, ← Category.assoc,
    simplicialJoinInr_naturality, Category.id_comp, simplicialJoinStdIso_inr]
  apply yonedaEquiv.injective
  rw [yonedaEquiv_map, SSet.const_comp, yonedaEquiv_const]
  apply stdSimplex.ext
  intro i
  change ((AugmentedSimplexCategory.inr' ⦋n + 1⦌ ⦋0⦌).toOrderHom) i = Fin.last (n + 2)
  rw [AugmentedSimplexCategory.inr'_eval]
  apply Fin.ext
  simp

private theorem suffixBoundary_firstVertex (n : ℕ) :
    (suffixPointJoinBaseToBoundary.{u} n).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      boundaryFirstVertex (n + 1) := by
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom (congr_app (suffixPointJoinBaseToBoundary_ι.{u} n) (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 0)
  have he : ((suffixPointJoinBaseToBoundary.{u} n).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)).val =
      (stdSimplex.δ (Fin.last (n + 2))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := h
  rw [he]
  apply stdSimplex.obj₀Equiv.injective
  change (Fin.last (n + 2)).succAbove (0 : Fin (n + 2)) = 0
  rw [Fin.succAbove_last]
  rfl

private theorem higherBoundaryFill {X : SSet.{u}} [X.Quasicategory] {x : X _⦋0⦌}
    (h : ∀ y : X _⦋0⦌, (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace x y)))
    (n : ℕ) (f : (∂Δ[n + 2] : SSet.{u}) ⟶ X)
    (hf : f.app (op ⦋0⦌) (boundaryFirstVertex (n + 1)) = x) :
    ∃ g : (Δ[n + 2] : SSet.{u}) ⟶ X, (boundary (n + 2)).ι ≫ g = f := by
  let P := (Δ[0] : SSet.{u})
  let A := (∂Δ[n + 1] : SSet.{u})
  let B := (Δ[n + 1] : SSet.{u})
  let i := (boundary (n + 1)).ι
  let y := f.app (op ⦋0⦌) (boundaryLastVertex (n + 1))
  let p := Under.mk (SSet.const y : P ⟶ X)
  let q : leftJoinExtensions (SSet.const y : P ⟶ X) ⟶ X :=
    leftJoinExtensionsProjection (SSet.const y : P ⟶ X)
  let L := simplicialJoinUnderRight P
  let adj := simplicialJoinUnderRightAdjunction P
  let sq := suffixPointJoinBoundary_isPushout.{u} n
  let d : L.obj A ⟶ p := Under.homMk (suffixPointJoinBoundaryToBoundary n ≫ f) (by
    change simplicialJoinInr A P ≫ suffixPointJoinBoundaryToBoundary n ≫ f = SSet.const y
    rw [← Category.assoc, suffixBoundary_apex, SSet.const_comp])
  let b := suffixPointJoinBaseToBoundary n ≫ f
  let a := (adj.homEquiv A p) d
  have w : CommSq a i q b := by
    constructor
    change (adj.homEquiv A p d) ≫ leftJoinExtensionsProjection p.hom = i ≫ b
    rw [simplicialJoinUnderRight_homEquiv_projection]
    change simplicialJoinInl A P ≫ suffixPointJoinBoundaryToBoundary n ≫ f =
      i ≫ suffixPointJoinBaseToBoundary n ≫ f
    rw [← Category.assoc, sq.w, Category.assoc]
  have hb : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ B) ≫ b = SSet.const x := by
    rw [SSet.const_comp]
    change SSet.const (f.app (op ⦋0⦌) ((suffixPointJoinBaseToBoundary n).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))) = SSet.const x
    rw [suffixBoundary_firstVertex, hf]
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection (SSet.const y)
  let E : pullback q ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ B) ≫ b) ≅
      rightMappingSpace x y := pullback.congrHom rfl hb
  have hv : (monomorphisms SSet.{u}).rlp
      (terminal.from (pullback q ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ B) ≫ b))) :=
    ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (Arrow.isoMk E (Iso.refl _) (terminalIsTerminal.hom_ext _ _))).2 (h y)
  have hw := hasLift_positiveBoundary_of_trivial_initialFiber q hq n w hv
  obtain ⟨l⟩ := hw.exists_lift
  let c := (adj.homEquiv B p).symm l.l
  let m : simplicialJoin B P ⟶ X := c.right
  have hd : L.map i ≫ c = d := by
    calc
      _ = (adj.homEquiv A p).symm (i ≫ l.l) :=
        (adj.homEquiv_naturality_left_symm (Y := p) i l.l).symm
      _ = (adj.homEquiv A p).symm a := congrArg (adj.homEquiv A p).symm l.fac_left
      _ = d := (adj.homEquiv A p).symm_apply_apply d
  have hc₀ : simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ m =
      suffixPointJoinBoundaryToBoundary n ≫ f := congrArg Under.Hom.right hd
  have hc₁ : simplicialJoinInl B P ≫ m = b := by
    calc
      _ = (adj.homEquiv B p c) ≫ q := (simplicialJoinUnderRight_homEquiv_projection c).symm
      _ = l.l ≫ q := congrArg (· ≫ q) ((adj.homEquiv B p).apply_symm_apply l.l)
      _ = b := l.fac_right
  let e := simplicialJoinStdIso.{u} (n + 1) 0
  refine ⟨e.inv ≫ m, sq.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, suffixPointJoinBoundaryToBoundary_ι n]
    change (simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ e.hom) ≫ (e.inv ≫ m) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, hc₀]
  · rw [← Category.assoc, suffixPointJoinBaseToBoundary_ι]
    rw [← suffixPointJoinStdIso_base]
    change (simplicialJoinInl B P ≫ e.hom) ≫ (e.inv ≫ m) = b
    rw [Category.assoc, Iso.hom_inv_id_assoc, hc₁]

/-- Initiality in a quasicategory is detected by contractibility of all
right mapping simplicial sets from the given vertex. -/
theorem isInitial_iff_rlp_monomorphisms_rightMappingSpace {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) : IsInitial X x ↔ ∀ y : X _⦋0⦌,
      (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace x y)) := by
  constructor
  · intro hx y
    rw [SSet.rlp_monomorphisms]
    exact rightMappingSpace_terminal_rlp_of_isInitial x y hx
  · intro h
    apply isInitial_iff_boundary.mpr
    intro n f hf
    cases n with
    | zero => exact oneBoundaryFill h f hf
    | succ n => exact higherBoundaryFill h n f hf

/-- A `κ`-right exact map preserves initial vertices (HTT Lemma 5.3.2.7). -/
theorem IsKappaRightExact.isInitial_image {C D : SSet.{u}} {f : C ⟶ D} {κ : Cardinal.{v}}
    (hf : IsKappaRightExact f κ) {x : C _⦋0⦌} (hx : IsInitial C x) :
    IsInitial D (f.app (op ⦋0⦌) x) := by
  have : D.Quasicategory := hf.targetQuasicategory
  exact (isInitial_iff_rlp_monomorphisms_rightMappingSpace _).2
    (hf.rlp_monomorphisms_rightMappingSpace_of_isInitial x hx)

end LeanFormalizations.Quasicategories
