module

public import LeanFormalizations.Quasicategories.FirstOuterHornFilling

import LeanFormalizations.Quasicategories.FibrationDuality
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Last outer horns with an invertible final edge

Ordinal reversal takes the last outer horn to the first and sends its final
edge to the initial edge. It reverses the backward edge and exchanges the
two inverse triangles. First outer horn filling therefore gives the other
half of Riehl–Verity Proposition D.4.6 in dimensions at least two.

The inverse-triangle reversal follows Brendan Murphy's
[Apache-2.0 atoms-formal development](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Op.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Inverse data in a simplicial set become inverse data for the reversed edge in its opposite. -/
theorem nonempty_invStruct_op {X : SSet.{u}} (e : X _⦋1⦌)
    (h : Nonempty (Edge.mk' e).InvStruct) :
    Nonempty (Edge.mk' (opObjEquiv.symm e : X.op _⦋1⦌)).InvStruct := by
  obtain ⟨inv⟩ := h
  refine ⟨{ inv := Edge.mk (opObjEquiv.symm inv.inv.edge) ?_ ?_
            homInvId := Edge.CompStruct.mk (opObjEquiv.symm inv.invHomId.simplex) ?_ ?_ ?_
            invHomId := Edge.CompStruct.mk (opObjEquiv.symm inv.homInvId.simplex) ?_ ?_ ?_ }⟩
  all_goals
    have rev₁ : (1 : Fin 2).rev = 0 := rfl
    have rev₀ : (0 : Fin 2).rev = 1 := rfl
    have rev₂₀ : (0 : Fin 3).rev = 2 := rfl
    have rev₂₁ : (1 : Fin 3).rev = 1 := rfl
    have rev₂₂ : (2 : Fin 3).rev = 0 := rfl
    have rev₀₀ : (0 : Fin 1).rev = 0 := rfl
    simp only [op_δ, op_σ, Edge.mk'_edge, Edge.mk_edge, Edge.id_edge, Equiv.apply_symm_apply,
      rev₁, rev₀, rev₂₀, rev₂₁, rev₂₂, rev₀₀, Edge.src_eq, Edge.tgt_eq,
      Edge.CompStruct.d₀, Edge.CompStruct.d₁, Edge.CompStruct.d₂]

private theorem finalEdge_card (n : ℕ) :
    ({Fin.last (0 + n + 2), (Fin.last (0 + n + 1)).castSucc, Fin.last (0 + n + 2)} :
      Finset (Fin (0 + n + 3))).card ≤ 0 + n + 2 := by
  rw [Finset.insert_comm, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)]
  exact le_trans Finset.card_le_two (by omega)

/-- The edge from the penultimate vertex to the last vertex in the last outer horn. -/
def lastOuterHornFinalEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) :=
  SSet.yonedaEquiv.symm
    (horn.edge (0 + n + 2) (Fin.last (0 + n + 2)) (Fin.last (0 + n + 1)).castSucc
      (Fin.last (0 + n + 2)) (Fin.le_last _) (finalEdge_card n))

/-- Including the last horn sends its final edge to the standard edge between the final vertices. -/
theorem lastOuterHornFinalEdge_comp_inclusion (n : ℕ) :
    lastOuterHornFinalEdge.{u} n ≫ (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι =
      stdSimplex.map (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
        (Fin.last (0 + n + 2)) (Fin.le_last _)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, lastOuterHornFinalEdge, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem yonedaEquiv_opEdgeMap {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv ((stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map f) =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv f) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective f
  rw [SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_app]
  have h : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h, Equiv.apply_symm_apply, op_id]
  simp

private theorem reverse_initialStandardEdge (n : ℕ) :
    (stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _)) :
      (Δ[1] : SSet.{u}) ⟶ Δ[0 + n + 2]) ≫ (stdSimplex.opIso ⦋0 + n + 2⦌).inv =
    (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.map
      (SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc (Fin.last (0 + n + 2)) (Fin.le_last _))) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, SSet.yonedaEquiv_comp]
  apply SSet.opObjEquiv.injective
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

private theorem opHornIso_at_reversedIndex (n : ℕ) (i j : Fin (n + 1)) (h : i.rev = j) :
    ∃ e : Arrow.mk (SSet.opFunctor.{u}.map (horn n i).ι) ≅ Arrow.mk (horn n j).ι,
      e.inv.right = (stdSimplex.opIso ⦋n⦌).inv := by
  subst j
  exact ⟨opHornIso n i, opHornIso_inv_right n i⟩

/-- A last outer horn of dimension at least two extends if its final edge has an inverse
with both inverse triangles (Riehl–Verity, Proposition D.4.6, last outer horn case). -/
theorem exists_lastOuterHornExtension_of_invStruct
    {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (f : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ X)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv (lastOuterHornFinalEdge n ≫ f))).InvStruct) :
    ∃ g : (Δ[0 + n + 2] : SSet.{u}) ⟶ X, (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ g = f := by
  let j := (horn.{u} (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let k := (horn.{u} (0 + n + 2) 0).ι
  have hIso : ∃ e : Arrow.mk (SSet.opFunctor.map j) ≅ Arrow.mk k,
      e.inv.right = (stdSimplex.opIso ⦋0 + n + 2⦌).inv :=
    opHornIso_at_reversedIndex _ _ _ (Fin.rev_last _)
  obtain ⟨e, he⟩ := hIso
  have : Mono j := by
    dsimp only [j]
    infer_instance
  have : Mono (SSet.opFunctor.map j) :=
    inferInstanceAs (Mono (SSet.opEquivalence.functor.map j))
  have hEdge : firstOuterHornInitialEdge n ≫ e.inv.left =
      (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (lastOuterHornFinalEdge n) := by
    apply (cancel_mono (SSet.opFunctor.map j)).1
    have hSquare : k ≫ e.inv.right = e.inv.left ≫ SSet.opFunctor.map j := (Arrow.w e.inv).symm
    calc
      _ = (firstOuterHornInitialEdge n ≫ k) ≫ e.inv.right := by
        exact (Category.assoc _ _ _).trans
          ((congrArg (firstOuterHornInitialEdge n ≫ ·) hSquare.symm).trans
            (Category.assoc _ _ _).symm)
      _ = _ := by
        dsimp only [j, k]
        rw [he, firstOuterHornInitialEdge_ι, reverse_initialStandardEdge, Category.assoc,
          ← Functor.map_comp, lastOuterHornFinalEdge_comp_inclusion]
  let f' : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X.op := e.inv.left ≫ SSet.opFunctor.map f
  have hImage : SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f') =
      SSet.opObjEquiv.symm (SSet.yonedaEquiv (lastOuterHornFinalEdge n ≫ f)) := by
    dsimp only [f']
    rw [← Category.assoc, hEdge, Category.assoc, ← Functor.map_comp, yonedaEquiv_opEdgeMap]
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f'))).InvStruct :=
    hImage ▸ nonempty_invStruct_op _ hf
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨g, hg⟩ := exists_firstOuterHornExtension_of_invStruct n f' hInv
  let full : SSet.opFunctor.{u}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  refine ⟨full.preimage (e.hom.right ≫ g), full.map_injective ?_⟩
  change SSet.opFunctor.map (j ≫ full.preimage (e.hom.right ≫ g)) = SSet.opFunctor.map f
  have hSquare : SSet.opFunctor.map j ≫ e.hom.right = e.hom.left ≫ k := (Arrow.w e.hom).symm
  have hg' : k ≫ g = f' := hg
  rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, ← Category.assoc, hSquare,
    Category.assoc, hg']
  exact Arrow.hom_inv_id_left_assoc e _

-- The final edge is the nonidentity arrow in the walking isomorphism.
example : ∃ f : (Λ[2, Fin.last 2] : SSet.{u}) ⟶ coherentIso.{u},
    SSet.yonedaEquiv (lastOuterHornFinalEdge 0 ≫ f) = coherentIso.hom.edge ∧
      ∃ g : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u}, (horn 2 (Fin.last 2)).ι ≫ g = f := by
  let f := (horn.{u} 2 (Fin.last 2)).ι ≫ SSet.yonedaEquiv.symm coherentIso.invHomId.simplex
  have hδ : SimplexCategory.mkOfLe (Fin.last 1).castSucc (Fin.last 2) (Fin.le_last _) =
      SimplexCategory.δ (0 : Fin 3) := by
    ext i : 3
    fin_cases i <;> rfl
  have hedge : SSet.yonedaEquiv (lastOuterHornFinalEdge 0 ≫ f) = coherentIso.hom.edge := by
    dsimp only [f]
    rw [← Category.assoc, lastOuterHornFinalEdge_comp_inclusion, hδ,
      SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
    exact coherentIso.invHomId.d₀
  exact ⟨f, hedge, exists_lastOuterHornExtension_of_invStruct 0 f
    ⟨coherentIso.invStructHom.ofEq hedge.symm⟩⟩

end LeanFormalizations.Quasicategories
