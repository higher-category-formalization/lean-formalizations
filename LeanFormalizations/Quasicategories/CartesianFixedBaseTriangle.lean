module

public import LeanFormalizations.Quasicategories.IteratedOvercategoryRelative
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import LeanFormalizations.Quasicategories.CartesianFibrations
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Cartesian factoring triangles in a point overcategory

A prescribed-target Cartesian lift of the base edge gives a factoring
triangle over the source degeneracy. The standard join identifies this
triangle with an edge in the actual point overcategory. Its endpoints
represent the two edges into the chosen target, and its image in the
base overcategory is a degenerate edge.

These are the factoring triangle and strict slice edge used in the
proof of HTT Proposition 2.4.2.4.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

private theorem join_point_face (i : Fin 2) :
    simplicialJoinBifunctor.map (stdSimplex.δ.{u} i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 1 0).hom =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc := by
  have h : tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) = SimplexCategory.δ i.castSucc := by
    fin_cases i <;> decide
  simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.δ, h] using
    simplicialJoinStdIso_naturality.{u} (SimplexCategory.δ i) (𝟙 ⦋0⦌)

private theorem join_point_degeneracy :
    simplicialJoinBifunctor.map (stdSimplex.σ.{u} (0 : Fin 1) ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        (simplicialJoinStdIso 0 0).hom =
      (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (0 : Fin 2) := by
  have h : tensorHomOf (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌) = SimplexCategory.σ (0 : Fin 2) := by
    decide
  simpa only [CategoryTheory.Functor.map_id, CosimplicialObject.σ, h] using
    simplicialJoinStdIso_naturality.{u} (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)

private theorem postcomp_app_right {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (v : (leftJoinExtensions p).obj d) :
    ((leftJoinExtensionsPostcomp p q).app d v).right = v.right ≫ q := rfl

private theorem map_right {K X : SSet.{u}} (p : K ⟶ X)
    {n m : SimplexCategory} (f : m ⟶ n) (v : (leftJoinExtensions p).obj (op n)) :
    ((leftJoinExtensions p).map f.op v).right =
      simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 K) ≫ v.right := rfl

set_option backward.isDefEq.respectTransparency false in
/-- A triangle whose image degenerates its first edge gives an edge of the
actual point overcategory over a constant base. Its two vertices represent
the two edges ending at the triangle's last vertex. -/
theorem exists_edgeInOvercategory_of_fixedBaseTriangle {X Y : SSet.{u}}
    (q : X ⟶ Y) (t : (Δ[2] : SSet.{u}) ⟶ X)
    (ht : t ≫ q = stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ t ≫ q) :
    let P := (Δ[0] : SSet.{u})
    let p := simplicialJoinInr Δ[1] P ≫ (simplicialJoinStdIso 1 0).hom ≫ t
    let h := leftJoinExtensionsPostcomp p q
    ∃ a : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions p,
      (∀ i : Fin 2, (simplicialJoinStdIso 0 0).inv ≫
        overcategoryConeDiagram p (SSet.yonedaEquiv (stdSimplex.δ i ≫ a)) =
          stdSimplex.δ i.castSucc ≫ t) ∧
      a ≫ h = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ a ≫ h := by
  dsimp only
  let P := (Δ[0] : SSet.{u})
  let p := simplicialJoinInr Δ[1] P ≫ (simplicialJoinStdIso 1 0).hom ≫ t
  let h := leftJoinExtensionsPostcomp p q
  let v := (leftJoinExtensionsSimplexEquiv p ⦋1⦌).symm
    ⟨(simplicialJoinStdIso 1 0).hom ≫ t, rfl⟩
  let a : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions p := SSet.yonedaEquiv.symm v
  have d (i : Fin 2) : overcategoryConeDiagram p (SSet.yonedaEquiv (stdSimplex.δ i ≫ a)) =
      (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.castSucc ≫ t := by
    rw [overcategoryConeDiagram_eq_right, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    change simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 P) ≫
        ((simplicialJoinStdIso 1 0).hom ≫ t) = _
    rw [← Category.assoc, join_point_face, Category.assoc]
  refine ⟨a, fun i ↦ ?_, ?_⟩
  · rw [d, Iso.inv_hom_id_assoc]
  · let x := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ a)
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have rhs : SSet.yonedaEquiv (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ a ≫ h) =
        (leftJoinExtensions (p ≫ q)).map (SimplexCategory.σ (0 : Fin 1)).op
          (h.app (op ⦋0⦌) x) := by
      have hh : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ a ≫ h) =
          h.app (op ⦋0⦌) x := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv_naturality (SimplexCategory.σ (0 : Fin 1))
        (stdSimplex.δ (1 : Fin 2) ≫ a ≫ h)).symm.trans
        (congrArg ((leftJoinExtensions (p ≫ q)).map (SimplexCategory.σ (0 : Fin 1)).op ·) hh)
    rw [rhs]
    apply Under.UnderMorphism.ext
    let m := simplicialJoinBifunctor.map (stdSimplex.σ (0 : Fin 1) ×ₘ 𝟙 P)
    calc
      _ = v.right ≫ q := postcomp_app_right p q (op ⦋1⦌) v
      _ = m ≫ (overcategoryConeDiagram p x ≫ q) := by
        let e := (simplicialJoinStdIso 0 0).hom
        let E := (simplicialJoinStdIso 1 0).hom
        let d₁ := stdSimplex.δ.{u} (1 : Fin 3)
        let s₀ := stdSimplex.σ.{u} (0 : Fin 2)
        have hx : overcategoryConeDiagram p x = e ≫ d₁ ≫ t := d 1
        have hm : m ≫ e = E ≫ s₀ := join_point_degeneracy
        calc
          _ = E ≫ t ≫ q := Category.assoc _ _ _
          _ = E ≫ s₀ ≫ d₁ ≫ t ≫ q := congrArg (E ≫ ·) ht
          _ = (m ≫ e) ≫ d₁ ≫ t ≫ q := by rw [hm, Category.assoc]
          _ = m ≫ (overcategoryConeDiagram p x ≫ q) := by
            rw [hx]
            simp only [Category.assoc]
      _ = m ≫ ((h.app (op ⦋0⦌)) x).right :=
        congrArg (m ≫ ·) ((congrArg (· ≫ q) (overcategoryConeDiagram_eq_right p x)).trans
          (postcomp_app_right p q (op ⦋0⦌) x).symm)
      _ = _ := (map_right (p ≫ q) (SimplexCategory.σ (0 : Fin 1)) (h.app (op ⦋0⦌) x)).symm

private theorem lastOuterHornFinalEdge_zero_eq : lastOuterHornFinalEdge.{u} 0 = horn₂₂.ι₁₂ := by
  apply (cancel_mono (horn 2 (2 : Fin 3)).ι).1
  refine (lastOuterHornFinalEdge_comp_inclusion 0).trans ?_
  rw [horn.ι_ι]
  apply congrArg stdSimplex.map
  ext i : 3
  fin_cases i <;> decide

private theorem δ₀_comp_σ₀ :
    stdSimplex.δ.{u} (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  change (stdSimplex.{u}).map (SimplexCategory.δ (0 : Fin 3)) ≫
    (stdSimplex.{u}).map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u})
  rw [← Functor.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫
    SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ from SimplexCategory.δ_comp_σ_self' rfl]
  exact CategoryTheory.Functor.map_id _ _

private theorem δ₁_comp_σ₀ :
    stdSimplex.δ.{u} (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  change (stdSimplex.{u}).map (SimplexCategory.δ (1 : Fin 3)) ≫
    (stdSimplex.{u}).map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 (Δ[1] : SSet.{u})
  rw [← Functor.map_comp, show SimplexCategory.δ (1 : Fin 3) ≫
    SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ from SimplexCategory.δ_comp_σ_succ' rfl]
  exact CategoryTheory.Functor.map_id _ _

/-- Every edge factors through a cartesian edge with the same base edge by
a triangle over the degeneracy at the source of the base edge. -/
theorem cartesianFibrations_factors_edge {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : cartesianFibrations p) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ c : (Δ[1] : SSet.{u}) ⟶ X, ∃ t : (Δ[2] : SSet.{u}) ⟶ X,
      IsCartesianEdge p c ∧ stdSimplex.δ (0 : Fin 3) ≫ t = c ∧
        stdSimplex.δ (1 : Fin 3) ≫ t = e ∧ t ≫ p = stdSimplex.σ (0 : Fin 2) ≫ e ≫ p := by
  let k := stdSimplex.δ.{u} (0 : Fin 2)
  obtain ⟨c, hcTarget, hcBase, hc⟩ := hp.2 (k ≫ e) (e ≫ p) (Category.assoc _ _ _)
  let H := horn₂₂.isPushout
  let d := H.desc e c hcTarget.symm
  let b := stdSimplex.σ (0 : Fin 2) ≫ e ≫ p
  have hd₀ : horn₂₂.ι₁₂ ≫ d = c := H.inr_desc _ _ _
  have hd₁ : horn₂₂.ι₀₂ ≫ d = e := H.inl_desc _ _ _
  have sq : CommSq d (horn 2 2).ι p b := ⟨by
    apply H.hom_ext
    · rw [← Category.assoc, hd₁, ← Category.assoc, horn.ι_ι]
      change e ≫ p = stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ e ≫ p
      rw [← Category.assoc (stdSimplex.δ (1 : Fin 3)), δ₁_comp_σ₀, Category.id_comp]
    · rw [← Category.assoc, hd₀, ← Category.assoc, horn.ι_ι, hcBase]
      change e ≫ p = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) ≫ e ≫ p
      rw [← Category.assoc (stdSimplex.δ (0 : Fin 3)), δ₀_comp_σ₀, Category.id_comp]⟩
  have hm : lastOuterHornFinalEdge.{u} 0 ≫ d = c := by
    rw [lastOuterHornFinalEdge_zero_eq]
    exact hd₀
  obtain ⟨lift⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p c).1 hc 0 sq hm).exists_lift
  have hl : (horn 2 (2 : Fin 3)).ι ≫ lift.l = d := lift.fac_left
  refine ⟨c, lift.l, hc, ?_, ?_, lift.fac_right⟩
  · rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc, hl]
    exact hd₀
  · rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc, hl]
    exact hd₁

end LeanFormalizations.Quasicategories
