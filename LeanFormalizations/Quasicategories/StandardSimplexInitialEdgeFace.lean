module

public import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
public import LeanFormalizations.Quasicategories.ZeroBoundaryHornJoinPushout

import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne

/-!
# Gluing the initial edge of a standard simplex to the opposite face

The pushout of the edge from zero to one and the face opposite zero along
their common vertex maps to the simplex by an inner-anodyne map. This is
the covariant form of the simplex decomposition used in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L502-L518).
-/

open CategoryTheory Limits MorphismProperty SSet
open scoped CategoryTheory.Prod Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

private abbrev initialVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)

private abbrev initialEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
  stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _))

/-- Including the zeroth vertex into any standard simplex is left anodyne. -/
theorem leftAnodyneExtensions_initialVertex (n : ℕ) :
    leftAnodyneExtensions (stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) := by
  cases n with
  | zero =>
    let : IsIso (initialVertex.{u} 0) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ stdSimplex.isTerminalObj₀ _
    exact leftFibrations.{u}.llp.of_isIso _
  | succ n =>
    have h : leftFibrations.{u}.llp
        (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n] ≫ (prefixPointJoinStdIso n).hom) :=
      leftFibrations.llp.comp_mem _ _ (leftAnodyneExtensions_simplicialJoinInl_point Δ[n])
        (leftFibrations.llp.of_isIso _)
    exact (congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] ↦ leftAnodyneExtensions f)
      (prefixPointJoinStdIso_point n)).mp h

private theorem initialEdge_terminal_vertex (n : ℕ) :
    stdSimplex.δ (0 : Fin 2) ≫ initialEdge.{u} n =
      initialVertex n ≫ stdSimplex.δ (0 : Fin (n + 2)) := by
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ stdSimplex.map _ =
    stdSimplex.map _ ≫ stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2)))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)

private theorem initialEdge_initial_vertex (n : ℕ) :
    initialVertex.{u} 1 ≫ initialEdge n = initialVertex (n + 1) := by
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  exact congrArg stdSimplex.map (SimplexCategory.Hom.ext_zero_left _ _ rfl)

/-- Joining the initial vertex map with a prepended point gives the initial edge. -/
theorem prefixPointJoinStdIso_map_initialVertex (n : ℕ) :
    simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫
      (prefixPointJoinStdIso n).hom =
        (prefixPointJoinStdIso 0).hom ≫
          stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)) := by
  apply simplicialJoinStd_hom_ext
  · calc
      _ = initialVertex (n + 1) := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp, prefixPointJoinStdIso_point]
      _ = _ := by rw [← Category.assoc, prefixPointJoinStdIso_point, initialEdge_initial_vertex]
  · calc
      _ = initialVertex n ≫ stdSimplex.δ (0 : Fin (n + 2)) := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, prefixPointJoinStdIso_base]
      _ = _ := by rw [← Category.assoc, prefixPointJoinStdIso_base, initialEdge_terminal_vertex]

/-- The actual pushout comparison defined by the initial edge and the first coface. -/
noncomputable def initialEdgeFaceComparison (n : ℕ) :
    pushout (stdSimplex.{u}.δ (0 : Fin 2))
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ⟶ (Δ[n + 1] : SSet.{u}) :=
  pushout.desc (initialEdge n) (stdSimplex.δ (0 : Fin (n + 2))) (initialEdge_terminal_vertex n)

@[reassoc (attr := simp)]
theorem initialEdgeFaceComparison_inl (n : ℕ) :
    pushout.inl _ _ ≫ initialEdgeFaceComparison.{u} n =
      stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem initialEdgeFaceComparison_inr (n : ℕ) :
    pushout.inr _ _ ≫ initialEdgeFaceComparison.{u} n = stdSimplex.δ (0 : Fin (n + 2)) :=
  pushout.inr_desc _ _ _

/-- The initial edge and the face opposite zero glue to the simplex by an inner-anodyne map. -/
theorem innerAnodyneExtensions_initialEdgeFaceComparison (n : ℕ) :
    SSet.innerAnodyneExtensions (initialEdgeFaceComparison.{u} n) := by
  let K := (∂Δ[0] : SSet.{u})
  let k : K ⟶ Δ[0] := (boundary 0).ι
  let j := initialVertex.{u} n
  let a := simplicialJoinInr K (Δ[0] : SSet.{u})
  let b := simplicialJoinInr K (Δ[n] : SSet.{u})
  let : IsIso a := isIso_simplicialJoinInr_boundary_zero _
  let : IsIso b := isIso_simplicialJoinInr_boundary_zero _
  let e := prefixPointJoinStdIso.{u} 0
  let s := e.hom ≫ pushout.inl (stdSimplex.δ (0 : Fin 2)) j
  let t := inv b ≫ pushout.inr (stdSimplex.δ (0 : Fin 2)) j
  have hp : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u})))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t := by
    refine (IsPushout.of_hasPushout (stdSimplex.δ (0 : Fin 2)) j).of_iso
      (asIso a) e.symm (asIso b) (Iso.refl _) ?_ ?_ ?_ ?_
    · change stdSimplex.δ (0 : Fin 2) ≫ e.inv =
        a ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u}))
      rw [simplicialJoinInr_naturality, Category.id_comp, ← prefixPointJoinStdIso_base,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · exact (simplicialJoinInr_naturality (𝟙 K) j).symm
    · simp [s]
    · simp [t]
  let d := prefixPointJoinStdIso.{u} n
  let v := initialEdgeFaceComparison.{u} n ≫ d.inv
  have hinl : pushout.inl (stdSimplex.δ (0 : Fin 2)) j ≫ initialEdgeFaceComparison n = initialEdge n :=
    initialEdgeFaceComparison_inl n
  have hinr : pushout.inr (stdSimplex.δ (0 : Fin 2)) j ≫ initialEdgeFaceComparison n =
      stdSimplex.δ (0 : Fin (n + 2)) :=
    initialEdgeFaceComparison_inr n
  have hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j) := by
    apply (cancel_mono d.hom).1
    simpa [s, v, d, e, hinl, Category.assoc] using (prefixPointJoinStdIso_map_initialVertex.{u} n).symm
  have ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[n] : SSet.{u})) := by
    apply (cancel_epi b).1
    apply (cancel_mono d.hom).1
    change b ≫ (t ≫ v) ≫ d.hom =
      (b ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[n] : SSet.{u}))) ≫ d.hom
    rw [simplicialJoinInr_naturality, Category.id_comp, prefixPointJoinStdIso_base]
    simp [t, v, d, b, hinr, Category.assoc]
  have hv := innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne j
    (leftAnodyneExtensions_initialVertex n) k hp hs ht
  change SSet.innerAnodyneExtensions (initialEdgeFaceComparison.{u} n ≫ d.inv) at hv
  rwa [SSet.innerAnodyneExtensions.cancel_right_of_respectsIso] at hv

end LeanFormalizations.Quasicategories
