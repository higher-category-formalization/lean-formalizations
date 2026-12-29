module

import LeanFormalizations.Quasicategories.SmoothVertexCriterion
import LeanFormalizations.Quasicategories.SmoothProductProjections
import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SmoothVertexCriterionTests

open SSet
noncomputable section

-- In dimension one the entire horn is the selected endpoint.
example : IsIso (SSet.const (rightHornLastVertex.{0} 0 1 (by decide)) : Δ[0] ⟶ _) := by
  have eq : (SSet.const (rightHornLastVertex.{0} 0 1 (by decide)) : Δ[0] ⟶ _) = terminalHornIso.hom := by
    apply (cancel_mono (horn.{0} 1 (1 : Fin 2)).ι).1
    rw [rightHornLastVertex_ι, terminalHornIso_hom_ι, stdSimplex.δ_zero_eq_const]
    rfl
  rw [eq]
  infer_instance

-- A right-anodyne vertex need not receive an actual edge from every vertex of a
-- non-quasicategory. In particular there is no single contraction of this horn directly to 2.
private abbrev H := (Λ[2, 1] : SSet.{0})
private theorem noLongEdge : ¬ ∃ e : H _⦋1⦌, e.val 0 = 0 ∧ e.val 1 = 2 := by
  rintro ⟨e, h₀, h₂⟩
  obtain ⟨j, hj, hmiss⟩ := (mem_horn_iff_notMem_range _ (1 : Fin 3)).1 e.property
  fin_cases j
  · exact hmiss ⟨0, h₀⟩
  · exact hj rfl
  · exact hmiss ⟨1, h₂⟩

example : rightAnodyneExtensions (SSet.const (rightHornLastVertex.{0} 1 1 (by decide)) : Δ[0] ⟶ H) ∧
    ¬ ∃ e : H _⦋1⦌, e.val 0 = 0 ∧ e.val 1 = 2 :=
  ⟨rightAnodyneExtensions_rightHornLastVertex 1 1 (by decide), noLongEdge⟩

-- The restriction theorem really accepts the identity diagram on the horn, even
-- though that diagram cannot extend over Δ²: the middle coface would be a long edge.
example : ¬ ∃ r : (Δ[2] : SSet.{0}) ⟶ H, (horn 2 (1 : Fin 3)).ι ≫ r = 𝟙 H := by
  rintro ⟨r, hr⟩
  let v (j : Fin 3) : H _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm j, by simp⟩
  have fixed (j : Fin 3) : r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j) = v j :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) (v j)
  let e := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ r)
  apply noLongEdge
  refine ⟨e, ?_, ?_⟩
  · have h := congrArg (fun z : H _⦋0⦌ ↦ z.val 0) (fixed 0)
    have w := ConcreteCategory.congr_hom (r.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3)))
    exact (congrArg (fun z : H _⦋0⦌ ↦ z.val 0) w).symm.trans h
  · have h := congrArg (fun z : H _⦋0⦌ ↦ z.val 0) (fixed 2)
    have w := ConcreteCategory.congr_hom (r.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3)))
    exact (congrArg (fun z : H _⦋0⦌ ↦ z.val 0) w).symm.trans h

-- In this nonextendable shape every prescribed boundary of a family of sections
-- extends if its last-vertex evaluation extends, over that very same fiber family.
example {E : SSet.{0}} (q : E ⟶ H) (hq : rightFibrations q) (n : ℕ)
    (a : (∂Δ[n] : SSet.{0}) ⟶ sectionSpace q (𝟙 H))
    (b : Δ[n] ⟶ pullback q ((SSet.const (rightHornLastVertex.{0} 1 1 (by decide))) ≫ 𝟙 H))
    (sq : CommSq a (boundary n).ι (pointSectionEvaluation q (𝟙 H) _) b) :
    ∃ l, (boundary n).ι ≫ l = a ∧ l ≫ pointSectionEvaluation q (𝟙 H)
      (SSet.const (rightHornLastVertex.{0} 1 1 (by decide))) = b := by
  have h := rlp_monomorphisms_pointSectionEvaluation_rightHorn hq 1 1 (by decide) (𝟙 H)
    (boundary n).ι (monomorphisms.infer_property _)
  obtain ⟨f⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨f.l, f.fac_left, f.fac_right⟩

private abbrev D := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev K := (SimplicialObject.const (Type 0)).obj Bool
private abbrev p : I ⨯ K ⟶ I := prod.fst
private abbrev v : D ⟶ I := stdSimplex.δ (0 : Fin 2)
private abbrev j : Over.mk v ⟶ Over.mk (𝟙 I) := Over.homMk v (Category.comp_id v)
private abbrev cmp := ((Over.pullback p).map j).left

-- The pulled-back point is the whole two-sheet fiber over the terminal vertex of Δ¹,
-- not a chosen vertex in the total space. Its inclusion is right anodyne, not an iso.
private def sheetPoint (b : Bool) : D ⟶ pullback v p :=
  pullback.lift (𝟙 D) (prod.lift v (SSet.const b : D ⟶ K)) (by simp [p])

private theorem sheet (b : Bool) :
    sheetPoint b ≫ cmp ≫ pullback.snd (𝟙 I) p ≫ (prod.snd : I ⨯ K ⟶ K) = SSet.const b := by
  simp [sheetPoint, cmp, Over.pullback_map_left]

example : rightAnodyneExtensions cmp ∧ sheetPoint false ≫ cmp ≠ sheetPoint true ≫ cmp := by
  refine ⟨(smoothMaps_iff_preserves_rightAnodyneVertices p).1 (smoothMaps_prod_fst I K) j
    rightAnodyneExtensions_terminalEndpoint, ?_⟩
  intro e
  have h := congrArg (· ≫ pullback.snd (𝟙 I) p ≫ (prod.snd : I ⨯ K ⟶ K)) e
  simp only [Category.assoc, sheet] at h
  have hh := congrArg (fun k : D ⟶ K ↦ k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) h
  exact Bool.noConfusion hh

example : ¬ Epi cmp := by
  intro epi
  let t : pullback (𝟙 I) p ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  have eq : cmp ≫ pullback.fst (𝟙 I) p = cmp ≫ t := by
    change pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst]
    change pullback.fst v p ≫ v = cmp ≫ t
    calc
      _ = pullback.fst v p ≫ SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
        congrArg (pullback.fst v p ≫ ·) stdSimplex.δ_zero_eq_const
      _ = SSet.const (stdSimplex.obj₀Equiv.symm 1) := SSet.comp_const _ _
      _ = _ := (SSet.comp_const cmp _).symm
  have h := (cancel_epi cmp).1 eq
  let z := (stdSimplex.δ (1 : Fin 2) : D ⟶ I)
  let s : D ⟶ pullback (𝟙 I) p := pullback.lift z (prod.lift z (SSet.const false : D ⟶ K)) (by simp [p])
  have bad : z = SSet.const (stdSimplex.obj₀Equiv.symm 1) :=
    (show s ≫ pullback.fst (𝟙 I) p = z from pullback.lift_fst _ _ _).symm.trans
      ((congrArg (s ≫ ·) h).trans (SSet.comp_const _ _))
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun m : D ⟶ I ↦ (SSet.yonedaEquiv m) 0) bad)

-- The terminal-vertex test detects an actual failure: pull the final vertex of the
-- walking edge back to its initial vertex. The source is empty and the target has a point.
private abbrev initialVertex : D ⟶ I := stdSimplex.δ (1 : Fin 2)
private theorem noCommonPoint (c : D ⟶ pullback v initialVertex) : False := by
  have h := congrArg (c ≫ ·) (pullback.condition (f := v) (g := initialVertex))
  have a : c ≫ pullback.fst v initialVertex = 𝟙 D := stdSimplex.isTerminalObj₀.hom_ext _ _
  have b : c ≫ pullback.snd v initialVertex = 𝟙 D := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, a, Category.id_comp, ← Category.assoc, b, Category.id_comp] at h
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun k : D ⟶ I ↦ (SSet.yonedaEquiv k) 0) h)

example : ¬ smoothMaps initialVertex := by
  intro smooth
  let k := ((Over.pullback initialVertex).map j).left
  have hk : rightAnodyneExtensions k :=
    (smoothMaps_iff_preserves_rightAnodyneVertices initialVertex).1 smooth j rightAnodyneExtensions_terminalEndpoint
  have rf : rightFibrations k := by
    rintro _ _ _ @⟨n, i, hi⟩
    constructor
    intro a b _
    exact (noCommonPoint ((SSet.const (rightHornLastVertex n i hi) : D ⟶ _) ≫ a)).elim
  let sq : CommSq (𝟙 _) k k (𝟙 _) := ⟨by simp⟩
  obtain ⟨l⟩ := ((hk k rf).sq_hasLift sq).exists_lift
  let b : D ⟶ pullback (𝟙 I) initialVertex := pullback.lift initialVertex (𝟙 D) (by simp)
  exact noCommonPoint (b ≫ l.l)

#print axioms rightHornLastVertex
#print axioms rightHornLastVertex_ι
#print axioms rightAnodyneExtensions_rightHornLastVertex
#print axioms rlp_monomorphisms_pointSectionEvaluation_rightHorn
#print axioms smoothMaps_iff_preserves_cofinalVertices
#print axioms smoothMaps_iff_preserves_rightAnodyneVertices
#print axioms smoothMaps_iff_preserves_rightCofinal
#print axioms smoothMaps_iff_preserves_cofinalVertexPairs
#print axioms smoothMaps_iff_allBaseChanges_preserve_rightCofinal

end
end LeanFormalizations.Quasicategories.SmoothVertexCriterionTests
