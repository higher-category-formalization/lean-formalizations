module

public import LeanFormalizations.Quasicategories.GeneralFatPointJoinEquivalence
public import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
public import LeanFormalizations.Quasicategories.FatJoinComparison
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Two pointed cases of the comparison of joins

For [Elements, Definition 4.3.8](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=125)
we need the two cone shapes over the span and cospan. The general
`fatJoin` uses two pushouts and a monoidal unit, while the existing
categorical equivalence for `pointFatJoin` uses one pushout and Δ[0].
Identify the pushouts, and reverse the cylinder in the cocone case.
Both comparisons preserve the diagram and vertex of
[Elements, Notation 4.2.6](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=120), pp. 106–107.
This concerns joins with one point only.

Mathlib [simplicial opposite](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Op.lean#L83-L98)
by Joël Riou (copyright 2025), [pushout criteria](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L458-L757)
and [pushout isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L303-L314)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits SSet MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe v
namespace LeanFormalizations.Quasicategories.FatConeComparison
noncomputable section

variable (J : SSet.{v})
abbrev pt : SSet.{v} := 𝟙_ SSet.{v}
private def ptIso : pt.{v} ≅ Δ[0] :=
  isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀
private local instance : opFunctor.{v}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor

variable {J} {X : SSet.{v}}

private def turn (e : X ≅ J) : (Δ[1] : SSet.{v}) ⊗ J ≅ X ⊗ Δ[1] :=
  (β_ _ _) ≪≫ (e.symm ⊗ᵢ Iso.refl _)

private theorem zero (e : X ≅ J) :
    leftCylinderEndpoint 0 J ≫ (turn e).hom = e.inv ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [turn, leftCylinderEndpoint]

private theorem one (e : X ≅ J) :
    leftCylinderEndpoint 1 J ≫ (turn e).hom = e.inv ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [turn, leftCylinderEndpoint]

variable (J)

private def front : Δ[1] ⊗ J ⟶ fatJoin pt J :=
  (turn (λ_ J)).hom ≫ fatJoinCylinder pt J

private theorem front_one : leftCylinderEndpoint 1 J ≫ front J = fatJoinInr pt J := by
  rw [front, ← Category.assoc, one, Category.assoc, ι₁_fatJoinCylinder]
  change (λ_ J).inv ≫ (λ_ J).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]

private theorem front_square :
    IsPushout (leftCylinderEndpoint 0 J) (stdSimplex.isTerminalObj₀.from J)
      (front J) (ptIso.inv ≫ fatJoinInl pt J) := by
  apply IsPushout.mk'
  · rw [front, ← Category.assoc, zero, Category.assoc, ι₀_fatJoinCylinder,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ fatJoinInl pt J) (toUnit_unique _ _)
  · intro T x y a b
    apply fatJoin.hom_ext
    · exact (cancel_epi ptIso.inv).mp (by simpa only [Category.assoc] using b)
    · exact (cancel_epi (turn (λ_ J)).hom).mp (by simpa only [front, Category.assoc] using a)
    · rw [← front_one, Category.assoc, Category.assoc, a]
  · intro T a b w
    let c := (turn (λ_ J)).inv ≫ a
    have u : SSet.ι₀ ≫ c = fst pt J ≫ ptIso.hom ≫ b := by
      apply (cancel_epi (λ_ J).inv).mp
      rw [← Category.assoc, ← zero, Category.assoc, show (turn (λ_ J)).hom ≫ c = a from
        Iso.hom_inv_id_assoc _ _, w, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have v : SSet.ι₁ ≫ c = snd pt J ≫ leftCylinderEndpoint 1 J ≫ a := by
      apply (cancel_epi (λ_ J).inv).mp
      rw [← Category.assoc, ← one, Category.assoc, show (turn (λ_ J)).hom ≫ c = a from
        Iso.hom_inv_id_assoc _ _]
      exact (Iso.inv_hom_id_assoc (λ_ J) _).symm
    refine ⟨fatJoin.desc _ _ _ u v, ?_, ?_⟩
    · rw [front, Category.assoc, fatJoin.cylinder_desc, show (turn (λ_ J)).hom ≫ c = a from
        Iso.hom_inv_id_assoc _ _]
    · rw [Category.assoc, fatJoin.inl_desc, Iso.inv_hom_id_assoc]

private def back : Δ[1] ⊗ J ⟶ fatJoin J pt :=
  (turn (ρ_ J)).hom ≫ fatJoinCylinder J pt

private theorem back_zero : leftCylinderEndpoint 0 J ≫ back J = fatJoinInl J pt := by
  rw [back, ← Category.assoc, zero, Category.assoc, ι₀_fatJoinCylinder]
  change (ρ_ J).inv ≫ (ρ_ J).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]

private theorem back_square :
    IsPushout (leftCylinderEndpoint 1 J) (stdSimplex.isTerminalObj₀.from J)
      (back J) (ptIso.inv ≫ fatJoinInr J pt) := by
  apply IsPushout.mk'
  · rw [back, ← Category.assoc, one, Category.assoc, ι₁_fatJoinCylinder,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ fatJoinInr J pt) (toUnit_unique _ _)
  · intro T x y a b
    apply fatJoin.hom_ext
    · rw [← back_zero, Category.assoc, Category.assoc, a]
    · exact (cancel_epi (turn (ρ_ J)).hom).mp (by simpa only [back, Category.assoc] using a)
    · exact (cancel_epi ptIso.inv).mp (by simpa only [Category.assoc] using b)
  · intro T a b w
    let c := (turn (ρ_ J)).inv ≫ a
    have u : SSet.ι₁ ≫ c = snd J pt ≫ ptIso.hom ≫ b := by
      apply (cancel_epi (ρ_ J).inv).mp
      rw [← Category.assoc, ← one, Category.assoc, show (turn (ρ_ J)).hom ≫ c = a from
        Iso.hom_inv_id_assoc _ _, w, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have v : SSet.ι₀ ≫ c = fst J pt ≫ leftCylinderEndpoint 0 J ≫ a := by
      apply (cancel_epi (ρ_ J).inv).mp
      rw [← Category.assoc, ← zero, Category.assoc, show (turn (ρ_ J)).hom ≫ c = a from
        Iso.hom_inv_id_assoc _ _]
      exact (Iso.inv_hom_id_assoc (ρ_ J) _).symm
    refine ⟨fatJoin.desc _ _ _ v u, ?_, ?_⟩
    · rw [back, Category.assoc, fatJoin.cylinder_desc, show (turn (ρ_ J)).hom ≫ c = a from
        Iso.hom_inv_id_assoc _ _]
    · rw [Category.assoc, fatJoin.inr_desc, Iso.inv_hom_id_assoc]

private theorem point_square :
    IsPushout (leftCylinderEndpoint 0 J) (stdSimplex.isTerminalObj₀.from J)
      (pointFatJoinCylinder J) (pointFatJoinPoint J) :=
  IsPushout.of_hasPushout _ _

private theorem reversed_square :
    IsPushout (leftCylinderEndpoint 0 J.op) (stdSimplex.isTerminalObj₀.from J.op)
      ((cylinderReverse J).hom ≫ opFunctor.map (back J))
      ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (ptIso.inv ≫ fatJoinInr J pt)) := by
  refine (opFunctor.map_isPushout (back_square J)).of_iso (Iso.refl _)
    (cylinderReverse J).symm (stdSimplex.opIso ⦋0⦌) (Iso.refl _) ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, Iso.comp_inv_eq]
    exact (cylinderReverse_hom_endpoint 0 J).symm
  · simp
  · simp

private theorem point_end :
    leftCylinderEndpoint 1 J ≫ pointFatJoinCylinder J ≫ pointFatJoinComparison J =
      simplicialJoinInr Δ[0] J := by
  rw [pointFatJoinComparison_onCylinder, leftCylinderEndpoint_one_cylinderToPrefixJoin]

private def joinReverse :
    simplicialJoin Δ[0] J.op ≅ (simplicialJoin J Δ[0]).op :=
  simplicialJoinBifunctor.mapIso
    (Iso.prod (stdSimplex.opIso ⦋0⦌).symm (Iso.refl J.op)) ≪≫ (simplicialJoinOpIso J Δ[0]).symm

private theorem joinReverse_end :
    simplicialJoinInr Δ[0] J.op ≫ (joinReverse J).hom =
      opFunctor.map (simplicialJoinInl J Δ[0]) := by
  rw [joinReverse, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq,
    simplicialJoinOpIso_inl]
  change _ ≫ simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.opIso ⦋0⦌).inv (𝟙 J.op)) = _
  rw [simplicialJoinInr_naturality, Category.id_comp]

private theorem joinReverse_vertex :
    simplicialJoinInl Δ[0] J.op ≫ (joinReverse J).hom =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialJoinInr J Δ[0]) := by
  rw [joinReverse, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, Iso.comp_inv_eq,
    Category.assoc, simplicialJoinOpIso_inr]
  change _ ≫ simplicialJoinBifunctor.map (Prod.mkHom (stdSimplex.opIso ⦋0⦌).inv (𝟙 J.op)) = _
  rw [simplicialJoinInl_naturality]

/-- Elements 4.2.6, ⊤ in the left cone, with source the tensor unit. -/
abbrev coneVertex : pt ⟶ simplicialJoin Δ[0] J :=
  stdSimplex.isTerminalObj₀.from pt ≫ simplicialJoinInl Δ[0] J

/-- Elements 4.2.6, ⊥ in the right cone, with source the tensor unit. -/
abbrev coconeVertex : pt ⟶ simplicialJoin J Δ[0] :=
  stdSimplex.isTerminalObj₀.from pt ≫ simplicialJoinInr J Δ[0]

private theorem point_cancel :
    ptIso.inv ≫ stdSimplex.isTerminalObj₀.from pt = 𝟙 _ :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Compare the two cone shapes, fixing the diagram and ⊤. -/
theorem coneEndpoints :
    ∃ f : fatJoin pt J ⟶ simplicialJoin Δ[0] J,
      categoricalEquivalences f ∧ fatJoinInr pt J ≫ f = simplicialJoinInr Δ[0] J ∧
        fatJoinInl pt J ≫ f = coneVertex J := by
  let e := (front_square J).isoIsPushout _ _ (point_square J)
  refine ⟨e.hom ≫ pointFatJoinComparison J, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _) (categoricalEquivalences_pointFatJoinComparison J), ?_, ?_⟩
  · have h : front J ≫ e.hom = pointFatJoinCylinder J :=
      (front_square J).inl_isoIsPushout_hom _ _ (point_square J)
    rw [← front_one, Category.assoc, ← Category.assoc (front J), h, point_end]
  · have h : (ptIso.inv ≫ fatJoinInl pt J) ≫ e.hom = pointFatJoinPoint J :=
      (front_square J).inr_isoIsPushout_hom _ _ (point_square J)
    apply (cancel_epi ptIso.inv).mp
    rw [← Category.assoc, ← Category.assoc, h, pointFatJoinComparison_onPoint, coneVertex,
      ← Category.assoc, point_cancel, Category.id_comp]

/-- The dual comparison is obtained by reversing the interval and
taking simplicial opposites. It also fixes the diagram and ⊥. -/
theorem coconeEndpoints :
    ∃ f : fatJoin J pt ⟶ simplicialJoin J Δ[0],
      categoricalEquivalences f ∧ fatJoinInl J pt ≫ f = simplicialJoinInl J Δ[0] ∧
        fatJoinInr J pt ≫ f = coconeVertex J := by
  let e := (reversed_square J).isoIsPushout _ _ (point_square J.op)
  let g := e.hom ≫ pointFatJoinComparison J.op ≫ (joinReverse J).hom
  refine ⟨opFunctor.preimage g, ?_, ?_, ?_⟩
  · rw [← categoricalEquivalences_op_iff, Functor.map_preimage]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso e.hom)
      (categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_pointFatJoinComparison J.op)
        (categoricalEquivalences.of_isIso (joinReverse J).hom))
  · apply opFunctor.map_injective
    rw [Functor.map_comp, Functor.map_preimage]
    have h : ((cylinderReverse J).hom ≫ opFunctor.map (back J)) ≫ e.hom =
        pointFatJoinCylinder J.op :=
      (reversed_square J).inl_isoIsPushout_hom _ _ (point_square J.op)
    have w : leftCylinderEndpoint 1 J.op ≫ (cylinderReverse J).hom ≫
        opFunctor.map (back J) = opFunctor.map (fatJoinInl J pt) := by
      rw [← Category.assoc, cylinderReverse_hom_endpoint, ← Functor.map_comp]
      exact congrArg opFunctor.map (back_zero J)
    unfold g
    rw [← w, Category.assoc, ← Category.assoc _ e.hom, h, ← Category.assoc _ (pointFatJoinComparison _),
      ← Category.assoc _ (pointFatJoinCylinder _ ≫ _), point_end, joinReverse_end]
  · apply (cancel_epi ptIso.inv).mp
    rw [coconeVertex, ← Category.assoc, ← Category.assoc, point_cancel, Category.id_comp]
    apply opFunctor.map_injective
    apply (cancel_epi (stdSimplex.opIso ⦋0⦌).inv).mp
    have h : ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (ptIso.inv ≫ fatJoinInr J pt)) ≫
        e.hom = pointFatJoinPoint J.op :=
      (reversed_square J).inr_isoIsPushout_hom _ _ (point_square J.op)
    rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc]
    unfold g
    rw [← Category.assoc, h, ← Category.assoc, pointFatJoinComparison_onPoint, joinReverse_vertex]

/-- Compare the two cone shapes, fixing the diagram. -/
theorem cone :
    ∃ f : fatJoin pt J ⟶ simplicialJoin Δ[0] J,
      categoricalEquivalences f ∧ fatJoinInr pt J ≫ f = simplicialJoinInr Δ[0] J := by
  obtain ⟨f, hf, h, _⟩ := coneEndpoints J
  exact ⟨f, hf, h⟩

/-- The dual comparison is obtained by reversing the interval and
taking simplicial opposites. It also fixes the diagram. -/
theorem cocone :
    ∃ f : fatJoin J pt ⟶ simplicialJoin J Δ[0],
      categoricalEquivalences f ∧ fatJoinInl J pt ≫ f = simplicialJoinInl J Δ[0] := by
  obtain ⟨f, hf, h, _⟩ := coconeEndpoints J
  exact ⟨f, hf, h⟩

end
end LeanFormalizations.Quasicategories.FatConeComparison
