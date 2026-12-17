module

public import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace
public import LeanFormalizations.Quasicategories.FibrationDuality
public import LeanFormalizations.Quasicategories.OvercategoryOpposite

import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The final-edge approximation to a mapping simplex

The last coface and the final edge adjoin along their shared vertex. In
[HTT Lemma 3.2.2.9, printed p. 182](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=200),
one replaces the final product in the mapping simplex by its restriction
to that union. The comparison is inner anodyne by the opposite of the
initial-edge comparison, followed by a cartesian product and a pushout.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev firstVertex (n : ℕ) : ⦋0⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.const ⦋0⦌ ⦋n⦌ 0

/-- The common vertex of the last face and the final edge, as a vertex of the face. -/
abbrev finalEdgeAttachingVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

private abbrev firstEdge (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)

/-- The edge from the penultimate vertex to the final vertex. -/
abbrev terminalSimplexEdge (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
  stdSimplex.map (SimplexCategory.mkOfLe
    (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.le_last _))

private theorem rev_firstVertex (n : ℕ) :
    SimplexCategory.rev.map (firstVertex n) =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n) := by
  apply SimplexCategory.Hom.ext_zero_left
  rw [SimplexCategory.rev_map_apply]
  exact Fin.rev_zero _

private theorem rev_firstEdge (n : ℕ) :
    SimplexCategory.rev.map (firstEdge n) =
      SimplexCategory.mkOfLe (Fin.last n).castSucc (Fin.last (n + 1)) (Fin.le_last _) := by
  apply SimplexCategory.Hom.ext_one_left
  · rw [SimplexCategory.rev_map_apply]
    change (1 : Fin (n + 2)).rev = (Fin.last n).castSucc
    apply Fin.ext
    simp [Fin.val_rev]
  · rw [SimplexCategory.rev_map_apply]
    exact Fin.rev_zero _

private theorem rev_map_rev {d e : SimplexCategory} (f : d ⟶ e) :
    SimplexCategory.rev.map (SimplexCategory.rev.map f) = f := by
  ext i
  simp

@[reassoc]
private theorem op_map_stdSimplex {d e : SimplexCategory} (f : d ⟶ e) :
    SSet.opFunctor.map (stdSimplex.{u}.map f) ≫ (stdSimplex.opIso e).hom =
      (stdSimplex.opIso d).hom ≫ stdSimplex.map (SimplexCategory.rev.map f) := by
  have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.rev.map f)
  rw [rev_map_rev] at h
  change stdSimplex.map (SimplexCategory.rev.map f) ≫ (stdSimplex.opIso e).inv =
    (stdSimplex.opIso d).inv ≫ SSet.opFunctor.map (stdSimplex.map f) at h
  apply (cancel_epi (stdSimplex.opIso d).inv).mp
  rw [← Category.assoc, ← h]
  simp

/-- The first vertex of the final edge is the last vertex of the last face. -/
theorem terminalSimplexEdge_first (n : ℕ) :
    stdSimplex.δ (1 : Fin 2) ≫ terminalSimplexEdge.{u} n =
      finalEdgeAttachingVertex.{u} n ≫ stdSimplex.{u}.δ (Fin.last (n + 1)) := by
  simp only [CosimplicialObject.δ, terminalSimplexEdge, finalEdgeAttachingVertex, ← Functor.map_comp]
  refine congrArg (stdSimplex.{u}.map) (SimplexCategory.Hom.ext_zero_left _ _ ?_)
  change (Fin.last n).castSucc = (Fin.last (n + 1)).succAbove (Fin.last n)
  exact (Fin.succAbove_last_apply (Fin.last n)).symm

/-- The last face and final edge glued at their common vertex. -/
abbrev finalEdgeFace (n : ℕ) : SSet.{u} :=
  pushout (stdSimplex.{u}.δ (1 : Fin 2)) (finalEdgeAttachingVertex.{u} n)

/-- The comparison defined by the final edge and the last coface. -/
def finalEdgeFaceComparison (n : ℕ) : finalEdgeFace.{u} n ⟶ Δ[n + 1] :=
  pushout.desc (terminalSimplexEdge n) (stdSimplex.{u}.δ (Fin.last (n + 1))) (terminalSimplexEdge_first n)

@[reassoc (attr := simp)]
theorem finalEdgeFaceComparison_inl (n : ℕ) :
    pushout.inl _ _ ≫ finalEdgeFaceComparison.{u} n = terminalSimplexEdge n :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem finalEdgeFaceComparison_inr (n : ℕ) :
    pushout.inr _ _ ≫ finalEdgeFaceComparison.{u} n =
      stdSimplex.δ (Fin.last (n + 1)) :=
  pushout.inr_desc _ _ _

/-- The inclusion of the last face and final edge into the simplex is inner anodyne. -/
theorem innerAnodyneExtensions_finalEdgeFaceComparison (n : ℕ) :
    SSet.innerAnodyneExtensions (finalEdgeFaceComparison.{u} n) := by
  let F := SSet.opFunctor.{u}
  let : PreservesColimits SSet.opFunctor.{u} :=
    SSet.opEquivalence.toAdjunction.leftAdjoint_preservesColimits
  let j := stdSimplex.{u}.map (firstVertex n)
  let e := stdSimplex.{u}.δ (0 : Fin 2)
  let a := (stdSimplex.opIso ⦋1⦌).inv ≫ F.map (pushout.inl e j)
  let b := (stdSimplex.opIso ⦋n⦌).inv ≫ F.map (pushout.inr e j)
  have po : IsPushout (stdSimplex.{u}.δ (1 : Fin 2)) (finalEdgeAttachingVertex.{u} n) a b := by
    refine (SSet.opFunctor.map_isPushout (IsPushout.of_hasPushout e j)).of_iso
      (stdSimplex.opIso ⦋0⦌) (stdSimplex.opIso ⦋1⦌) (stdSimplex.opIso ⦋n⦌)
      (Iso.refl _) ?_ ?_ ?_ ?_
    · simpa only [e, CosimplicialObject.δ, SimplexCategory.rev_map_δ, Fin.rev_zero,
        show (Fin.last 1 : Fin 2) = 1 from rfl] using
        (op_map_stdSimplex.{u} (SimplexCategory.δ (0 : Fin 2)))
    · simpa only [rev_firstVertex] using (op_map_stdSimplex.{u} (firstVertex n))
    · simp [a, F]
    · simp [b, F]
  let q : finalEdgeFace.{u} n ⟶ Δ[n + 1] :=
    po.isoPushout.inv ≫ F.map (initialEdgeFaceComparison n) ≫ (stdSimplex.opIso ⦋n + 1⦌).hom
  have hq : SSet.innerAnodyneExtensions q :=
    SSet.innerAnodyneExtensions.comp_mem _ _ (SSet.innerAnodyneExtensions.of_isIso _)
      (SSet.innerAnodyneExtensions.comp_mem _ _
        (innerAnodyneExtensions_op (innerAnodyneExtensions_initialEdgeFaceComparison n))
        (SSet.innerAnodyneExtensions.of_isIso _))
  convert hq using 1
  apply pushout.hom_ext
  · rw [finalEdgeFaceComparison_inl]
    dsimp only [q]
    rw [IsPushout.inl_isoPushout_inv_assoc]
    dsimp only [a]
    rw [Category.assoc, ← F.map_comp_assoc, initialEdgeFaceComparison_inl]
    rw [op_map_stdSimplex, Iso.inv_hom_id_assoc, rev_firstEdge]
  · rw [finalEdgeFaceComparison_inr]
    dsimp only [q]
    rw [IsPushout.inr_isoPushout_inv_assoc]
    dsimp only [b]
    rw [Category.assoc, ← F.map_comp_assoc, initialEdgeFaceComparison_inr]
    rw [CosimplicialObject.δ, CosimplicialObject.δ, op_map_stdSimplex, Iso.inv_hom_id_assoc,
      SimplexCategory.rev_map_δ, Fin.rev_zero]

variable {K T : SSet.{u}} {n : ℕ}

/-- The replacement pushout retaining the last face and the final edge of
the product over the simplex. -/
abbrev finalEdgeApproximation (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) : SSet.{u} :=
  pushout (K ◁ pushout.inr (stdSimplex.δ (1 : Fin 2)) (finalEdgeAttachingVertex.{u} n)) a

/-- The map from the actual cylinder of the final fiber into the approximation. -/
def finalEdgeCylinderMap (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) :
    K ⊗ (Δ[1] : SSet.{u}) ⟶ finalEdgeApproximation a :=
  (K ◁ pushout.inl (stdSimplex.δ (1 : Fin 2)) (finalEdgeAttachingVertex.{u} n)) ≫ pushout.inl _ _

/-- The approximation attaches that entire cylinder to the old stage
along its first endpoint. -/
theorem isPushout_finalEdgeCylinder (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) :
    IsPushout (K ◁ stdSimplex.δ (1 : Fin 2)) ((K ◁ finalEdgeAttachingVertex.{u} n) ≫ a)
      (finalEdgeCylinderMap a) (pushout.inr _ _) := by
  let e := stdSimplex.{u}.δ (1 : Fin 2)
  let j := finalEdgeAttachingVertex.{u} n
  have first := (tensorLeft K).map_isPushout (IsPushout.of_hasPushout e j)
  have second := IsPushout.of_hasPushout (K ◁ pushout.inr e j) a
  exact (first.flip.paste_horiz second.flip).flip

/-- A monic attachment of the shared endpoint makes the whole cylinder
inclusion monic. -/
theorem mono_finalEdgeCylinderMap (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T)
    (ha : Mono ((K ◁ finalEdgeAttachingVertex.{u} n) ≫ a)) :
    Mono (finalEdgeCylinderMap a) :=
  (monomorphisms SSet.{u}).of_isPushout (isPushout_finalEdgeCylinder a) ha

/-- The comparison with the full product attachment, using its actual pushout maps. -/
def finalEdgeApproximationComparison (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) :
    finalEdgeApproximation a ⟶ pushout (K ◁ stdSimplex.{u}.δ (Fin.last (n + 1))) a :=
  pushout.desc ((K ◁ finalEdgeFaceComparison n) ≫ pushout.inl _ _) (pushout.inr _ _) (by
    rw [← Category.assoc, ← whiskerLeft_comp, finalEdgeFaceComparison_inr, pushout.condition])

@[reassoc (attr := simp)]
theorem finalEdgeApproximationComparison_inl (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) :
    pushout.inl _ _ ≫ finalEdgeApproximationComparison a =
      (K ◁ finalEdgeFaceComparison n) ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem finalEdgeApproximationComparison_inr (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) :
    pushout.inr _ _ ≫ finalEdgeApproximationComparison a = pushout.inr _ _ :=
  pushout.inr_desc _ _ _

/-- The cylinder enters the full attachment along the actual final edge. -/
@[reassoc]
theorem finalEdgeCylinderMap_comparison (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) :
    finalEdgeCylinderMap a ≫ finalEdgeApproximationComparison a =
      (K ◁ terminalSimplexEdge n) ≫ pushout.inl _ _ := by
  rw [finalEdgeCylinderMap, Category.assoc, finalEdgeApproximationComparison_inl,
    ← Category.assoc, ← whiskerLeft_comp, finalEdgeFaceComparison_inl]

/-- The comparison with any given full attachment is inner anodyne when its
two leg equations have the specified final-edge and old-stage maps. -/
theorem innerAnodyneExtensions_of_isPushout_finalEdgeApproximation
    (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) {X : SSet.{u}}
    {s : K ⊗ (Δ[n + 1] : SSet.{u}) ⟶ X} {t : T ⟶ X}
    (full : IsPushout (K ◁ stdSimplex.δ (Fin.last (n + 1))) a s t)
    {c : finalEdgeApproximation a ⟶ X}
    (hs : pushout.inl _ _ ≫ c = (K ◁ finalEdgeFaceComparison n) ≫ s)
    (ht : pushout.inr _ _ ≫ c = t) :
    SSet.innerAnodyneExtensions c := by
  let j := K ◁ pushout.inr (stdSimplex.δ (1 : Fin 2)) (finalEdgeAttachingVertex.{u} n)
  let f := K ◁ finalEdgeFaceComparison n
  have outer : IsPushout (j ≫ f) a s (pushout.inr _ _ ≫ c) := by
    rw [ht]
    dsimp only [j, f]
    rw [← whiskerLeft_comp, finalEdgeFaceComparison_inr]
    exact full
  have square := outer.of_left hs.symm (IsPushout.of_hasPushout j a)
  exact SSet.innerAnodyneExtensions.of_isPushout square.flip
    ((innerAnodyneExtensions_finalEdgeFaceComparison n).whiskerLeft K)

/-- The comparison with the canonical full pushout is inner anodyne. -/
theorem innerAnodyneExtensions_finalEdgeApproximationComparison (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ T) :
    SSet.innerAnodyneExtensions (finalEdgeApproximationComparison a) :=
  innerAnodyneExtensions_of_isPushout_finalEdgeApproximation a (IsPushout.of_hasPushout _ _)
    (finalEdgeApproximationComparison_inl a) (finalEdgeApproximationComparison_inr a)

end

end LeanFormalizations.Quasicategories
