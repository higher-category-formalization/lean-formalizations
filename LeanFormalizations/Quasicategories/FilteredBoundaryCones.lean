module

public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout

/-!

# Boundary diagrams in filtered quasicategories

A standard boundary has finitely many nondegenerate simplices. Its right
cone is the last outer horn, with the boundary embedded in the last
coface. This gives the forward implication of HTT Lemma 5.3.1.14.

-/

public section

open CategoryTheory Limits SSet
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

private noncomputable def initialBoundaryZero : IsInitial (∂Δ[0] : SSet.{u}) := by
  rw [SSet.boundary_zero]
  exact SSet.Subcomplex.isInitialBot

/-- The base boundary is included in the last outer horn of the next simplex. -/
noncomputable def boundaryToLastHorn (n : ℕ) :
    (∂Δ[n] : SSet.{u}) ⟶ Λ[n + 1, Fin.last (n + 1)] :=
  match n with
  | 0 => initialBoundaryZero.to _
  | n + 1 => simplicialJoinInl (∂Δ[n + 1] : SSet.{u}) Δ[0] ≫
      (suffixPointJoinBoundaryIso n).hom

/-- The base boundary in the horn is literally the boundary of the last coface. -/
@[reassoc]
theorem boundaryToLastHorn_comp_ι (n : ℕ) :
    boundaryToLastHorn.{u} n ≫ (horn (n + 1) (Fin.last (n + 1))).ι =
      (boundary n).ι ≫ stdSimplex.δ (Fin.last (n + 1)) := by
  cases n with
  | zero => exact initialBoundaryZero.hom_ext _ _
  | succ n =>
    dsimp only [boundaryToLastHorn]
    rw [Category.assoc, suffixPointJoinBoundaryIso_hom_ι, ← Category.assoc,
      simplicialJoinInl_naturality, Category.assoc, suffixPointJoinStdIso_base]

/-- In a `κ`-filtered quasicategory, a diagram on a standard boundary extends
over the actual last outer horn. At `κ = ℵ₀` this is the forward implication
of HTT Lemma 5.3.1.14. -/
theorem IsKappaFiltered.extend_boundaryToLastHorn {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (n : ℕ) (f : (∂Δ[n] : SSet.{u}) ⟶ C) :
    ∃ g : (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ C,
      boundaryToLastHorn n ≫ g = f := by
  have hsmall : IsKappaSmall (∂Δ[n] : SSet.{u}) Cardinal.aleph0.{v} :=
    (isKappaSmall_aleph0_iff _).2 inferInstance
  obtain ⟨cone, hcone⟩ := hC.extend (hsmall.of_le hC.isRegular.aleph0_le) f
  cases n with
  | zero =>
    let collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] :=
      stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    exact ⟨(horn 1 (Fin.last 1)).ι ≫ collapse ≫
      simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[0] ≫ cone, initialBoundaryZero.hom_ext _ _⟩
  | succ n =>
    refine ⟨(suffixPointJoinBoundaryIso n).inv ≫ cone, ?_⟩
    dsimp only [boundaryToLastHorn]
    rw [Category.assoc, Iso.hom_inv_id_assoc, hcone]

end LeanFormalizations.Quasicategories
