module

public import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Joining the boundary of a vertex and a horn

The initial left boundary gives the span of the actual boundary–horn joins
in degree zero. Its right inclusions transport the prefixed point-horn pushout
to the span of the dual of HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private noncomputable def initialBoundaryZero : IsInitial (∂Δ[0] : SSet.{u}) := by
  rw [SSet.boundary_zero]
  exact SSet.Subcomplex.isInitialBot

/-- The right inclusion into a join with the boundary of a vertex is an isomorphism. -/
theorem isIso_simplicialJoinInr_boundary_zero (Y : SSet.{u}) :
    IsIso (simplicialJoinInr (∂Δ[0] : SSet.{u}) Y) := by
  let e : (⊥_ SSet.{u}) ≅ (∂Δ[0] : SSet.{u}) :=
    initialIsInitial.uniqueUpToIso initialBoundaryZero
  let t := simplicialJoinBifunctor.mapIso (e.prod (Iso.refl Y))
  let : IsIso (simplicialJoinInr (⊥_ SSet.{u}) Y) := isIso_simplicialJoinInr_initial Y
  have h : simplicialJoinInr (⊥_ SSet.{u}) Y ≫ t.hom =
      simplicialJoinInr (∂Δ[0] : SSet.{u}) Y := by
    change simplicialJoinInr (⊥_ SSet.{u}) Y ≫
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 Y) = _
    rw [simplicialJoinInr_naturality, Category.id_comp]
  rw [← h]
  infer_instance

/-- The boundary arm of the degree-zero span maps into the shifted horn. -/
noncomputable def zeroBoundaryJoinToHorn {n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (∂Δ[0] : SSet.{u}) Δ[n + 1] ⟶ Λ[n + 2, i.succ] :=
  let : IsIso (simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1]) :=
    isIso_simplicialJoinInr_boundary_zero Δ[n + 1]
  inv (simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1]) ≫ prefixPointJoinBaseToHorn i

/-- The boundary arm agrees with its join inclusion in the ambient simplex. -/
theorem zeroBoundaryJoinToHorn_comp_inclusion {n : ℕ} (i : Fin (n + 2)) :
    zeroBoundaryJoinToHorn.{u} i ≫ (SSet.horn (n + 2) i.succ).ι =
      simplicialJoinBifunctor.map ((SSet.boundary 0).ι ×ₘ 𝟙 Δ[n + 1]) ≫
        (prefixPointJoinStdIso (n + 1)).hom := by
  let e := simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1]
  let : IsIso e := isIso_simplicialJoinInr_boundary_zero _
  apply (cancel_epi e).1
  have h : e ≫ zeroBoundaryJoinToHorn i = prefixPointJoinBaseToHorn i := by
    change e ≫ (inv e ≫ prefixPointJoinBaseToHorn i) = _
    simp
  rw [← Category.assoc, ← Category.assoc, h, prefixPointJoinBaseToHorn_ι]
  change _ = (simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1] ≫
    simplicialJoinBifunctor.map ((SSet.boundary 0).ι ×ₘ 𝟙 Δ[n + 1])) ≫
      (prefixPointJoinStdIso (n + 1)).hom
  rw [simplicialJoinInr_naturality, Category.id_comp, prefixPointJoinStdIso_base]

/-- The actual boundary–horn joins for a vertex have the shifted horn as pushout. -/
theorem zeroBoundaryHornJoin_isPushout {n : ℕ} (i : Fin (n + 2)) :
    IsPushout
      (simplicialJoinBifunctor.map ((SSet.boundary 0).ι ×ₘ 𝟙 (Λ[n + 1, i] : SSet.{u})))
      (simplicialJoinBifunctor.map (𝟙 (∂Δ[0] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι))
      (prefixPointJoinHornToHorn i) (zeroBoundaryJoinToHorn i) := by
  let left := simplicialJoinInr (∂Δ[0] : SSet.{u}) Λ[n + 1, i]
  let right := simplicialJoinInr (∂Δ[0] : SSet.{u}) Δ[n + 1]
  let : IsIso left := isIso_simplicialJoinInr_boundary_zero _
  let : IsIso right := isIso_simplicialJoinInr_boundary_zero _
  refine (prefixPointJoinHorn_isPushout.{u} i).of_iso (asIso left) (Iso.refl _) (asIso right)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · dsimp only [left, asIso_hom, Iso.refl_hom]
    rw [simplicialJoinInr_naturality, Category.id_comp, Category.comp_id]
  · exact (simplicialJoinInr_naturality (𝟙 (∂Δ[0] : SSet.{u})) (SSet.horn (n + 1) i).ι).symm
  · simp
  · change prefixPointJoinBaseToHorn i ≫ 𝟙 _ =
      right ≫ (inv right ≫ prefixPointJoinBaseToHorn i)
    simp

/-- The degree-zero pushout inclusion for a left horn is inner anodyne. -/
theorem zeroBoundaryHornJoin_innerAnodyne {n : ℕ} (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions.{u}
      ((SSet.horn (n + 2) i.succ).ι ≫ (prefixPointJoinStdIso (n + 1)).inv) := by
  rw [SSet.innerAnodyneExtensions.cancel_right_of_respectsIso]
  exact SSet.innerAnodyneExtensions.horn_ι (Fin.succ_pos i)
    (by simpa only [Fin.succ_last] using Fin.succ_lt_succ_iff.mpr hi)

end LeanFormalizations.Quasicategories
