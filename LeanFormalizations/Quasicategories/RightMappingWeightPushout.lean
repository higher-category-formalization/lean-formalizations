module

public import LeanFormalizations.Quasicategories.RightMappingWeight
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The pushout for the realized right mapping weight

In [HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L261-L283)
the Hom defining Qⁿ is taken between the two marks of the realization of Jⁿ.
We exhibit this realization as a pushout of the standard-simplex values of
the realization functor. The legs are natural for all ordinal maps and keep
track of both marks. For coherent realization the resulting span is the
one of thickened ordinals.
-/

@[expose] public section

open CategoryTheory Limits AugmentedSimplexCategory
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace LeanFormalizations.Quasicategories.RightMappingWeightPushout

noncomputable section

variable {C : Type w} [Category.{v} C] {R : SSet.{u} ⥤ C}
  {T : CosimplicialObject C} (e : SSet.stdSimplex ⋙ R ≅ T) {n m : ℕ}

/-- The cone leg, using the join isomorphism before applying realization. -/
def coneLeg (n : ℕ) : T.obj ⦋n + 1⦌ ⟶ R.obj (rightMappingWeight.obj ⦋n⦌) :=
  e.inv.app ⦋n + 1⦌ ≫ R.map (simplicialJoinStdIso n 0).inv ≫
    R.map (pushout.inl (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0]) (SSet.stdSimplex.isTerminalObj₀.from Δ[n]))

/-- The point leg is the realized source mark in standard-simplex coordinates. -/
def pointLeg (n : ℕ) : T.obj ⦋0⦌ ⟶ R.obj (rightMappingWeight.obj ⦋n⦌) :=
  e.inv.app ⦋0⦌ ≫ R.map (rightMappingWeightSource.app ⦋n⦌)

private theorem nat_inv {a b : SimplexCategory} (f : a ⟶ b) :
    T.map f ≫ e.inv.app b = e.inv.app a ≫ R.map (SSet.stdSimplex.map f) :=
  e.inv.naturality f

/-- Preservation is needed only for the defining collapsed-cone pushout.
The new square uses the initial block and constant map in the ordinal
category, with exactly the original realized vertex. -/
theorem isPushout (n : ℕ) [PreservesColimit (span (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0])
    (SSet.stdSimplex.isTerminalObj₀.from Δ[n])) R] :
    IsPushout (T.map (inl' ⦋n⦌ ⦋0⦌)) (T.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
      (coneLeg e n) (pointLeg e n) := by
  have h := (IsPushout.of_hasPushout (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0])
    (SSet.stdSimplex.isTerminalObj₀.from Δ[n])).map R
  refine h.of_iso' (e.symm.app ⦋n⦌)
    (e.symm.app ⦋n + 1⦌ ≪≫ R.mapIso (simplicialJoinStdIso n 0).symm)
    (e.symm.app ⦋0⦌) (Iso.refl _) ?_ ?_ ?_ ?_
  · change e.inv.app ⦋n⦌ ≫ _ = _ ≫ e.inv.app ⦋n + 1⦌ ≫ R.map (simplicialJoinStdIso n 0).inv
    erw [← Category.assoc, nat_inv e (inl' ⦋n⦌ ⦋0⦌), Category.assoc, ← R.map_comp,
      ← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change e.inv.app ⦋n⦌ ≫ _ = _ ≫ e.inv.app ⦋0⦌
    rw [nat_inv, SSet.stdSimplex.isTerminalObj₀.hom_ext
      (SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0))
      (SSet.stdSimplex.isTerminalObj₀.from Δ[n])]
  · exact (Category.assoc _ _ _).trans (Category.comp_id (coneLeg e n)).symm
  · exact (Category.comp_id (pointLeg e n)).symm

/-- The source mark is precisely the image of the collapsed point. -/
theorem source (n : ℕ) :
    e.hom.app ⦋0⦌ ≫ pointLeg e n = R.map (rightMappingWeightSource.app ⦋n⦌) := by
  rw [pointLeg, Iso.hom_inv_id_app_assoc]

/-- The target mark is the image of the last vertex of the cone. -/
theorem target (n : ℕ) :
    e.hom.app ⦋0⦌ ≫ T.map (inr' ⦋n⦌ ⦋0⦌) ≫ coneLeg e n =
      R.map (rightMappingWeightTarget.app ⦋n⦌) := by
  erw [coneLeg, ← Category.assoc (T.map _), nat_inv, Category.assoc, Iso.hom_inv_id_app_assoc,
    ← Category.assoc, ← R.map_comp, ← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, ← R.map_comp]
  rfl

/-- The induced map on the realized weight preserves the collapsed point. -/
theorem pointLeg_naturality (f : ⦋n⦌ ⟶ ⦋m⦌) :
    pointLeg e n ≫ R.map (rightMappingWeight.map f) = pointLeg e m := by
  rw [pointLeg, Category.assoc, ← R.map_comp, rightMappingWeightSource_map]
  rfl

/-- On the cone leg the induced map uses the ordinal sum of the operator
with the identity of the extra point. -/
theorem coneLeg_naturality (f : ⦋n⦌ ⟶ ⦋m⦌) :
    coneLeg e n ≫ R.map (rightMappingWeight.map f) =
      T.map (tensorHomOf f (𝟙 ⦋0⦌)) ≫ coneLeg e m := by
  have h := simplicialJoinStdIso_naturality.{u} f (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at h
  have h' := congrArg (fun k ↦ (simplicialJoinStdIso n 0).inv ≫ k ≫
    (simplicialJoinStdIso m 0).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h'
  unfold coneLeg
  erw [Category.assoc, Category.assoc, ← R.map_comp, ← Category.assoc (T.map _), nat_inv,
    Category.assoc, ← Category.assoc (R.map (SSet.stdSimplex.map _)), ← R.map_comp]
  erw [rightMappingCone_inl_map, ← Category.assoc (simplicialJoinStdIso n 0).inv, h',
    R.map_comp, R.map_comp]
  rfl

end

end LeanFormalizations.Quasicategories.RightMappingWeightPushout
