module

public import LeanFormalizations.Quasicategories.RightMappingSpaceZeroContraction
public import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct

/-!
# Right anodyneness of a final vertex inclusion

The pushout-product of a vertex inclusion and the terminal one-horn
prescribes compatible lifts on the upper endpoint and the vertex cylinder.
A pointed contraction then gives the required lift on the lower endpoint.
In particular this applies to the identity in a point overcategory, as in
[HTT §4.1.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L526-L544).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A point inclusion is right anodyne if the walking-arrow contraction
to it fixes the point. -/
theorem rightAnodyneExtensions_of_pointedContraction {W : SSet.{u}} {v : W _⦋0⦌}
    (h : (SSet.RelativeMorphism.ofSimplex₀ (𝟙 W) v v rfl).Homotopy
      (SSet.RelativeMorphism.const (y := v))) :
    rightAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ W) := by
  intro E B p hp
  constructor
  intro a b sq
  let P := SSet.Subcomplex.ofSimplex v
  let T := SSet.horn.{u} 1 1
  let A := P.unionProd T
  let z : E _⦋0⦌ := SSet.yonedaEquiv a
  have hz : (SSet.const z : Δ[0] ⟶ E) = a :=
    (SSet.yonedaEquiv_symm_zero z).symm.trans (Equiv.symm_apply_apply _ _)
  have hzb : p.app (Opposite.op ⦋0⦌) z = b.app (Opposite.op ⦋0⦌) v := by
    rw [← SSet.yonedaEquiv_comp, sq.w, SSet.const_comp, SSet.yonedaEquiv_const]
  have upper : (W ◁ T.ι) = fst W (T : SSet.{u}) ≫ SSet.ι₁ := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    apply Prod.ext
    · rfl
    · apply SSet.stdSimplex.ext
      intro k
      rcases (SSet.mem_horn_iff_notMem_range x.2.val (1 : Fin 2)).1 x.2.property with
        ⟨j, hj, hjrange⟩
      change x.2.val k = 1
      have j0 : j = 0 := (by decide : ∀ j : Fin 2, j ≠ 1 → j = 0) j hj
      subst j
      exact (by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) _ (fun eq ↦ hjrange ⟨k, eq⟩)
  have side : (P.ι ▷ (Δ[1] : SSet.{u})) ≫ h.h = SSet.const v := by
    rw [h.rel, SSet.const_comp, SSet.comp_const]
    rfl
  have w : (SSet.const z : (A : SSet.{u}) ⟶ E) ≫ p = A.ι ≫ h.h ≫ b := by
    apply (SSet.Subcomplex.unionProd.isPushout P T).hom_ext
    · rw [SSet.const_comp, SSet.comp_const,
        SSet.Subcomplex.unionProd.ι₁_ι_assoc, upper, Category.assoc, h.h₁_assoc]
      change _ = fst W (T : SSet.{u}) ≫ SSet.const v ≫ b
      rw [SSet.const_comp, SSet.comp_const, hzb]
    · rw [SSet.const_comp, SSet.comp_const,
        SSet.Subcomplex.unionProd.ι₂_ι_assoc, ← Category.assoc (P.ι ▷ _), side,
        SSet.const_comp, hzb]
  have han : rightAnodyneExtensions T.ι :=
    fun _ _ q hq ↦ hq _ (rightHornInclusions.intro 1 (by decide))
  have hl : HasLiftingProperty A.ι p := rightAnodyneExtensions_cartesianPushoutProduct han
    (SSet.Subcomplex.unionProd.pushoutObjObj P T) p hp
  let s : CommSq (SSet.const z) A.ι p (h.h ≫ b) := ⟨w⟩
  obtain ⟨l⟩ := (hl.sq_hasLift s).exists_lift
  let vP : (P : SSet.{u}) _⦋0⦌ := ⟨v, SSet.Subcomplex.mem_ofSimplex_obj v⟩
  have pointFactor : (SSet.const v : Δ[0] ⟶ W) = SSet.const vP ≫ P.ι := by
    rw [SSet.const_comp]
    rfl
  have lower : (SSet.const v : Δ[0] ⟶ W) ≫ SSet.ι₀ =
      SSet.const vP ≫ SSet.ι₀ ≫ SSet.Subcomplex.unionProd.ι₂ P T ≫ A.ι := by
    rw [SSet.Subcomplex.unionProd.ι₂_ι, pointFactor, Category.assoc, SSet.ι₀_comp]
  refine ⟨⟨{ l := SSet.ι₀ ≫ l.l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · rw [← Category.assoc, lower, Category.assoc, Category.assoc, Category.assoc,
      l.fac_left, SSet.comp_const, SSet.comp_const, SSet.comp_const]
    exact hz
  · rw [Category.assoc, l.fac_right, h.h₀_assoc]
    exact Category.id_comp _

/-- The inclusion of a final vertex of a simplicial set is right anodyne. -/
theorem IsFinal.rightAnodyneExtensions_point {W : SSet.{u}} {v : W _⦋0⦌} (hv : IsFinal W v) :
    rightAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ W) := by
  obtain ⟨h⟩ := hv.exists_pointedContraction
  exact rightAnodyneExtensions_of_pointedContraction h

end LeanFormalizations.Quasicategories
