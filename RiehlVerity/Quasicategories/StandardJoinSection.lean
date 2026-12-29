module

public import RiehlVerity.Quasicategories.FatJoinNormalForm
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# A section over the two ends of the standard join

[Elements, Exercise 4.2.i](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=122), printed p. 108.
The ordinary join is the simplex of the ordered sum by `simplicialJoinStdIso`.
For the fat join the mixed summand retains both whole ordinal maps.
The interval coordinate of our section is the canonical join color.
It suffices to check the composite on the two blocks because the
target identifies with a standard simplex.

Related [Book construction](https://github.com/higher-category-formalization/higher-topos-theory/blob/8e34bba90997acf82bc18dd50e42fedbad927d4d/HigherToposTheory/Chapter4/FatJoinSimplices.lean#L172-L224)
(lean-formalizations contributors, 2026, Apache-2.0) uses the same
ordinal projections. Here the proof uses endpoint retractions and
`simplicialJoinStd_hom_ext` in Shared, independently of the Book.

Pinned Mathlib (Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`):
[standard simplices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L65-L84)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright 2021 Kim Morrison),
[ordinal block inclusions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplexCategory/Augmented/Monoidal.lean#L173-L185)
by Robin Carlier (copyright 2025).
-/

public section

open CategoryTheory MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u
namespace LeanFormalizations.Quasicategories.StandardJoinSection
noncomputable section
variable (m n : ℕ)

/-- Pure simplices and, for each surjective time map, a pair of ordinal maps. -/
@[expose] def degree (k : ℕ) :
    (fatJoin (Δ[m] : SSet.{u}) Δ[n]) _⦋k⦌ ≃
      (⦋k⦌ ⟶ ⦋m⦌) ⊕ (({t : ⦋k⦌ ⟶ ⦋1⦌ // Function.Surjective t.toOrderHom} ×
        (⦋k⦌ ⟶ ⦋m⦌) × (⦋k⦌ ⟶ ⦋n⦌)) ⊕ (⦋k⦌ ⟶ ⦋n⦌)) :=
  (fatJoinDegreeEquiv _ _ k).trans (Equiv.sumCongr stdSimplex.objEquiv (Equiv.sumCongr
    (Equiv.prodCongr (Equiv.subtypeEquiv stdSimplex.objEquiv (fun _ ↦ Iff.rfl))
      (Equiv.prodCongr stdSimplex.objEquiv stdSimplex.objEquiv)) stdSimplex.objEquiv))

/-- Under restriction a mixed simplex may land in either pure block.
The same formula works for constant time maps. -/
theorem degree_restrict {k l : ℕ} (a : ⦋l⦌ ⟶ ⦋k⦌)
    (x : ⦋k⦌ ⟶ ⦋m⦌) (y : ⦋k⦌ ⟶ ⦋n⦌) (t : ⦋k⦌ ⟶ ⦋1⦌) :
    degree.{u} m n l ((fatJoin Δ[m] Δ[n]).map a.op ((fatJoinCylinder _ _).app _
      ((stdSimplex.objEquiv.symm x, stdSimplex.objEquiv.symm y), stdSimplex.objEquiv.symm t))) = by
      classical
      exact if h : Function.Surjective (a ≫ t).toOrderHom then
        .inr (.inl (⟨a ≫ t, h⟩, a ≫ x, a ≫ y))
      else if (a ≫ t).toOrderHom 0 = 0 then .inl (a ≫ x) else .inr (.inr (a ≫ y)) := by
  classical
  erw [← NatTrans.naturality_apply (fatJoinCylinder _ _) a.op, degree,
    Equiv.trans_apply, fatJoinDegreeEquiv_cylinder]
  split_ifs <;> first | rfl | contradiction

private def firstBlock : ⦋m + n + 1⦌ ⟶ ⦋m⦌ :=
  SimplexCategory.mkHom
    ⟨fun i ↦ ⟨min i.val m, by omega⟩, fun _ _ h ↦ min_le_min_right m (Fin.le_iff_val_le_val.mp h)⟩

private def lastBlock : ⦋m + n + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom
    ⟨fun i ↦ ⟨i.val - (m + 1), by omega⟩, fun _ _ h ↦ Nat.sub_le_sub_right h _⟩

open AugmentedSimplexCategory in
private theorem first_id : inl' ⦋m⦌ ⦋n⦌ ≫ firstBlock m n = 𝟙 _ := by
  apply SimplexCategory.Hom.ext
  ext i
  change min ((inl' ⦋m⦌ ⦋n⦌).toOrderHom i).val m = i.val
  simp only [inl'_eval, Fin.val_cast, Fin.val_castAdd]
  exact min_eq_left (Nat.le_of_lt_succ i.isLt)

open AugmentedSimplexCategory in
private theorem last_id : inr' ⦋m⦌ ⦋n⦌ ≫ lastBlock m n = 𝟙 _ := by
  apply SimplexCategory.Hom.ext
  ext i
  change ((inr' ⦋m⦌ ⦋n⦌).toOrderHom i).val - (m + 1) = i.val
  simp [inr'_eval]

private def pair : simplicialJoin (Δ[m] : SSet.{u}) Δ[n] ⟶ Δ[m] ⊗ Δ[n] :=
  (simplicialJoinStdIso m n).hom ≫
    lift (stdSimplex.map (firstBlock m n)) (stdSimplex.map (lastBlock m n))

/-- The two ordinal retractions give the spatial coordinates. The color gives time. -/
def split : simplicialJoin (Δ[m] : SSet.{u}) Δ[n] ⟶ fatJoin Δ[m] Δ[n] :=
  lift (pair m n) (simplicialJoinColor _ _) ≫ fatJoinCylinder _ _

theorem color : split.{u} m n ≫ fatJoinProjection _ _ = simplicialJoinColor _ _ := by
  rw [split, Category.assoc, fatJoinCylinder_projection, CartesianMonoidalCategory.lift_snd]

theorem left : simplicialJoinInl _ _ ≫ split.{u} m n = fatJoinInl _ _ := by
  have h : simplicialJoinInl _ _ ≫ lift (pair.{u} m n) (simplicialJoinColor _ _) =
      (simplicialJoinInl _ _ ≫ pair m n) ≫ SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, simplicialJoinInl_color,
        stdSimplex.δ_one_eq_const, SSet.comp_const, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
  rw [split, ← Category.assoc, h, Category.assoc, ι₀_fatJoinCylinder, ← Category.assoc,
    pair, ← Category.assoc, simplicialJoinStdIso_inl, Category.assoc,
    Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, ← Category.assoc,
    ← stdSimplex.map_comp, first_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

theorem right : simplicialJoinInr _ _ ≫ split.{u} m n = fatJoinInr _ _ := by
  have h : simplicialJoinInr _ _ ≫ lift (pair.{u} m n) (simplicialJoinColor _ _) =
      (simplicialJoinInr _ _ ≫ pair m n) ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, simplicialJoinInr_color,
        stdSimplex.δ_zero_eq_const, SSet.comp_const, Category.assoc, SSet.ι₁_snd, SSet.comp_const]
  rw [split, ← Category.assoc, h, Category.assoc, ι₁_fatJoinCylinder, ← Category.assoc,
    pair, ← Category.assoc, simplicialJoinStdIso_inr, Category.assoc,
    Category.assoc, CartesianMonoidalCategory.lift_snd_assoc, ← Category.assoc,
    ← stdSimplex.map_comp, last_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

/-- Exercise 4.2.i. After the ordinal sum identification the two blocks
detect maps, so no choice of a particular presentation of the comparison is needed. -/
theorem split_comp :
    split.{u} m n ≫ fatJoinComparison _ _ = 𝟙 _ := by
  apply (cancel_mono (simplicialJoinStdIso m n).hom).mp
  apply simplicialJoinStd_hom_ext
  · rw [← Category.assoc, ← Category.assoc, left, fatJoinInl_comparison, Category.id_comp]
  · rw [← Category.assoc, ← Category.assoc, right, fatJoinInr_comparison, Category.id_comp]

end
end LeanFormalizations.Quasicategories.StandardJoinSection
