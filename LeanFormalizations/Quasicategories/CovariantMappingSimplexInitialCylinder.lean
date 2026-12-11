module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexInitialEdgeApproximation
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

import LeanFormalizations.Quasicategories.CovariantMappingSimplexFibers
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# The initial edge cylinder of a covariant mapping simplex

The first-coface attachment uses the first transition of the diagram.
After restricting the initial product to the edge and opposite face,
the resulting approximation attaches the initial edge cylinder to the
tail mapping simplex at the cylinder's final endpoint. This identifies
the cylinder attachment in the covariant form of
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L500-L525).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

private abbrev tailCoface (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ (0 : Fin (n + 2))

private abbrev initialVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)

private abbrev initialTransition {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    A.obj 0 ⟶ A.obj ((tailCoface n).toOrderHom 0) :=
  A.map (homOfLE (Fin.zero_le ((tailCoface n).toOrderHom 0)))

/-- The actual tail attachment uses the first transition on the product fiber. -/
theorem covariantMappingSimplexTailAttachment_eq_initialTransition {n : ℕ}
    (A : Fin (n + 2) ⥤ SSet.{u}) :
    let δ := SimplexCategory.δ (0 : Fin (n + 2))
    covariantMappingSimplexProductRestriction A (stdSimplex.map δ) ≫
      (isPullback_covariantMappingSimplexMap A δ).isoPullback.inv =
    (A.map (homOfLE (Fin.zero_le (δ.toOrderHom 0))) ▷ (Δ[n] : SSet.{u})) ≫
      covariantMappingSimplexInitialProductMap (δ.toOrderHom.toFunctor ⋙ A) := by
  let δ := tailCoface n
  let B := δ.toOrderHom.toFunctor ⋙ A
  let h := isPullback_covariantMappingSimplexMap A δ
  let : Mono (stdSimplex.map δ : (Δ[n] : SSet.{u}) ⟶ Δ[n + 1]) := by
    change Mono (stdSimplex.δ (0 : Fin (n + 2)))
    infer_instance
  let : Mono (covariantMappingSimplexMap A δ) := h.mono_fst_of_mono
  change covariantMappingSimplexProductRestriction A (stdSimplex.map δ) ≫ h.isoPullback.inv =
    (initialTransition A ▷ (Δ[n] : SSet.{u})) ≫ covariantMappingSimplexInitialProductMap B
  apply (cancel_mono (covariantMappingSimplexMap A δ)).1
  rw [Category.assoc, h.isoPullback_inv_fst, covariantMappingSimplexProductRestriction_fst]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, z⟩
  let s := stdSimplex.objEquiv z
  have hs : (stdSimplex.map δ).app d z = stdSimplex.objEquiv.symm (s ≫ δ) := by
    exact (congrArg (fun w ↦ (stdSimplex.map δ).app d w)
      (stdSimplex.objEquiv.symm_apply_apply z)).symm.trans (stdSimplex.objEquiv_symm_comp s δ).symm
  change (covariantMappingSimplexInitialProductMap A).app d (x, (stdSimplex.map δ).app d z) =
    (covariantMappingSimplexMap A δ).app d
      ((covariantMappingSimplexInitialProductMap B).app d ((initialTransition A).app d x, z))
  rw [hs, covariantMappingSimplexInitialProductMap_app, covariantMappingSimplexInitialProductMap_app,
    Equiv.apply_symm_apply]
  refine Sigma.ext rfl (heq_of_eq ?_)
  change (A.map (homOfLE (Fin.zero_le ((s ≫ δ).toOrderHom 0)))).app d x =
    ((initialTransition A ≫ A.map
      (δ.toOrderHom.toFunctor.map (homOfLE (Fin.zero_le (s.toOrderHom 0))))).app d) x
  rw [initialTransition, ← A.map_comp]
  exact congrArg (fun f ↦ (A.map f).app d x) (Subsingleton.elim _ _)

/-- The cylinder on the initial fiber enters the approximation through its initial edge. -/
noncomputable def covariantMappingSimplexInitialCylinderMap {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    A.obj 0 ⊗ (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplexInitialEdgeApproximation A :=
  (A.obj 0 ◁ pushout.inl (stdSimplex.{u}.δ (0 : Fin 2)) (initialVertex n)) ≫ pushout.inl _ _

/-- The initial-edge approximation attaches the cylinder to the tail along its final endpoint. -/
theorem isPushout_covariantMappingSimplexInitialEdgeCylinder {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    let δ := SimplexCategory.δ (0 : Fin (n + 2))
    IsPushout (A.obj 0 ◁ stdSimplex.δ (0 : Fin 2))
      ((A.map (homOfLE (Fin.zero_le (δ.toOrderHom 0))) ▷ (Δ[0] : SSet.{u})) ≫
        ((δ.toOrderHom.toFunctor ⋙ A).obj 0 ◁
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫
        covariantMappingSimplexInitialProductMap (δ.toOrderHom.toFunctor ⋙ A))
      (covariantMappingSimplexInitialCylinderMap A) (pushout.inr _ _) := by
  let δ := tailCoface n
  let B := δ.toOrderHom.toFunctor ⋙ A
  let j := initialVertex.{u} n
  let e := stdSimplex.{u}.δ (0 : Fin 2)
  let g := covariantMappingSimplexProductRestriction A (stdSimplex.map δ) ≫
    (isPullback_covariantMappingSimplexMap A δ).isoPullback.inv
  have attach : (A.obj 0 ◁ j) ≫ g =
      (initialTransition A ▷ (Δ[0] : SSet.{u})) ≫ (B.obj 0 ◁ j) ≫
        covariantMappingSimplexInitialProductMap B := by
    have hg : g = (initialTransition A ▷ (Δ[n] : SSet.{u})) ≫
        covariantMappingSimplexInitialProductMap B :=
      covariantMappingSimplexTailAttachment_eq_initialTransition A
    rw [hg, ← Category.assoc, whisker_exchange, Category.assoc]
    rfl
  have first := (tensorLeft (A.obj 0)).map_isPushout (IsPushout.of_hasPushout e j)
  have second := IsPushout.of_hasPushout (A.obj 0 ◁ pushout.inr e j) g
  have result := (first.flip.paste_horiz second.flip).flip
  change IsPushout (A.obj 0 ◁ e) ((A.obj 0 ◁ j) ≫ g)
    (covariantMappingSimplexInitialCylinderMap A) (pushout.inr _ _) at result
  rw [attach] at result
  exact result

/-- The cylinder maps to the full mapping simplex by the initial product restricted to the actual initial edge. -/
theorem covariantMappingSimplexInitialCylinderMap_comparison {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) :
    covariantMappingSimplexInitialCylinderMap A ≫ covariantMappingSimplexInitialEdgeComparison A =
      (A.obj 0 ◁ stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _))) ≫
        covariantMappingSimplexInitialProductMap A := by
  rw [covariantMappingSimplexInitialCylinderMap, Category.assoc,
    covariantMappingSimplexInitialEdgeComparison_inl, ← Category.assoc,
    ← whiskerLeft_comp, initialEdgeFaceComparison_inl]

set_option backward.isDefEq.respectTransparency false in
private theorem initialProductMap_at_initialVertex {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    (A.obj 0 ◁ initialVertex.{u} n) ≫ covariantMappingSimplexInitialProductMap A =
      fst (A.obj 0) (Δ[0] : SSet.{u}) ≫
        (covariantMappingSimplexZeroIso
          ((SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).toOrderHom.toFunctor ⋙ A)).inv ≫
        covariantMappingSimplexMap A (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) := by
  let vertex := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, z⟩
  let c := SimplexCategory.const d.unop ⦋0⦌ 0
  have hz : stdSimplex.objEquiv z = c := Subsingleton.elim _ _
  have hs : (stdSimplex.map vertex).app d z = stdSimplex.objEquiv.symm (c ≫ vertex) := by
    rw [← hz]
    exact (congrArg (fun w ↦ (stdSimplex.map vertex).app d w)
      (stdSimplex.objEquiv.symm_apply_apply z)).symm.trans
        (stdSimplex.objEquiv_symm_comp (stdSimplex.objEquiv z) vertex).symm
  change (covariantMappingSimplexInitialProductMap A).app d
      (x, (stdSimplex.map vertex).app d z) =
    (covariantMappingSimplexMap A vertex).app d
      ((covariantMappingSimplexZeroIso (vertex.toOrderHom.toFunctor ⋙ A)).inv.app d x)
  rw [hs, covariantMappingSimplexInitialProductMap_app, Equiv.apply_symm_apply]
  have h : homOfLE (Fin.zero_le (0 : Fin (n + 1))) = 𝟙 _ := Subsingleton.elim _ _
  change (⟨c ≫ vertex, (A.map (homOfLE (Fin.zero_le (0 : Fin (n + 1))))).app d x⟩ :
    (covariantMappingSimplex A).obj d) = _
  rw [h, A.map_id, covariantMappingSimplexZeroIso_inv_app]
  rfl

private theorem mono_initialProductMap_at_initialVertex {n : ℕ} (A : Fin (n + 1) ⥤ SSet.{u}) :
    Mono ((A.obj 0 ◁ initialVertex.{u} n) ≫ covariantMappingSimplexInitialProductMap A) := by
  rw [initialProductMap_at_initialVertex]
  let vertex := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0
  let : Mono (stdSimplex.map vertex : (Δ[0] : SSet.{u}) ⟶ Δ[n]) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have hMap : Mono (covariantMappingSimplexMap A vertex) :=
    (isPullback_covariantMappingSimplexMap A vertex).mono_fst_of_mono
  have hFst : Mono (fst (A.obj 0) (Δ[0] : SSet.{u})) := by
    let : IsIso (fst (A.obj 0) (Δ[0] : SSet.{u})) :=
      (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ (BinaryFan.mk _ _)).1
        ⟨CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _⟩
    infer_instance
  let e := covariantMappingSimplexZeroIso (vertex.toOrderHom.toFunctor ⋙ A)
  change Mono (fst (A.obj 0) (Δ[0] : SSet.{u}) ≫ e.inv ≫ covariantMappingSimplexMap A vertex)
  have hInv : Mono e.inv := inferInstance
  exact mono_comp' hFst (mono_comp' hInv hMap)

/-- A monic first transition makes the actual initial cylinder inclusion monic. -/
theorem mono_covariantMappingSimplexInitialCylinderMap {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u})
    [hfirst : Mono (A.map (homOfLE (Fin.zero_le (1 : Fin (n + 2)))))] :
    Mono (covariantMappingSimplexInitialCylinderMap A) := by
  let : Mono (initialTransition A) := hfirst
  let B := (tailCoface n).toOrderHom.toFunctor ⋙ A
  let : Mono (initialTransition A ▷ (Δ[0] : SSet.{u})) :=
    (tensorRight (Δ[0] : SSet.{u})).map_mono _
  let : Mono ((B.obj 0 ◁ initialVertex.{u} n) ≫ covariantMappingSimplexInitialProductMap B) :=
    mono_initialProductMap_at_initialVertex B
  exact (monomorphisms SSet.{u}).of_isPushout
    (isPushout_covariantMappingSimplexInitialEdgeCylinder A) (by
      change Mono ((initialTransition A ▷ (Δ[0] : SSet.{u})) ≫
        (B.obj 0 ◁ initialVertex.{u} n) ≫ covariantMappingSimplexInitialProductMap B)
      infer_instance)

/-- The actual product with the two-endpoint boundary embeds in the mapping-simplex approximation. -/
theorem mono_covariantMappingSimplexInitialCylinderBoundary {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u})
    [Mono (A.map (homOfLE (Fin.zero_le (1 : Fin (n + 2)))))] :
    Mono ((A.obj 0 ◁ ∂Δ[1].ι) ≫ covariantMappingSimplexInitialCylinderMap A) := by
  let : Mono (A.obj 0 ◁ ∂Δ[1].ι) := (tensorLeft (A.obj 0)).map_mono _
  let : Mono (covariantMappingSimplexInitialCylinderMap A) :=
    mono_covariantMappingSimplexInitialCylinderMap A
  infer_instance

end LeanFormalizations.Quasicategories
