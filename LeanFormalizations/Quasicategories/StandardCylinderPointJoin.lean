module

public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Standard simplex cylinders and joins with a point

The two join models of mapping simplices receive natural maps from a
standard simplex cylinder. The lower and upper sides are sent to the
two ordered blocks of the join. Taking one block to be a point gives
the two comparisons needed for HTT §1.2.2.
-/

public section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

private def cylinderOrdinalBlocks {n p q : ℕ} (left : ⦋n⦌ ⟶ ⦋p⦌) (right : ⦋n⦌ ⟶ ⦋q⦌) :
    (Fin 2 × Fin (n + 1)) →o Fin (p + q + 2) where
  toFun j := if j.1 = 0 then (inl' ⦋p⦌ ⦋q⦌).toOrderHom (left.toOrderHom j.2)
    else (inr' ⦋p⦌ ⦋q⦌).toOrderHom (right.toOrderHom j.2)
  monotone' := by
    intro x y h
    by_cases hy : y.1 = 0
    · have hx : x.1 = 0 := le_antisymm (hy ▸ h.1) (Fin.zero_le _)
      simpa only [hx, hy, ite_true] using
        (inl' ⦋p⦌ ⦋q⦌).toOrderHom.monotone (left.toOrderHom.monotone h.2)
    · by_cases hx : x.1 = 0
      · simp only [hx, hy, ite_true, ite_false, inl'_eval, inr'_eval, Fin.le_def]
        change (left.toOrderHom x.2).val ≤ p + 1 + (right.toOrderHom y.2).val
        have hleft : (left.toOrderHom x.2).val < p + 1 := (left.toOrderHom x.2).isLt
        omega
      · simpa only [hx, hy, ite_false] using
          (inr' ⦋p⦌ ⦋q⦌).toOrderHom.monotone (right.toOrderHom.monotone h.2)

private def cylinderToOrdinalBlocks {n p q : ℕ} (left : ⦋n⦌ ⟶ ⦋p⦌)
    (right : ⦋n⦌ ⟶ ⦋q⦌) : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) ⟶ Δ[p + q + 1] where
  app d := ↾fun z ↦ SSet.stdSimplex.objMk
    ((cylinderOrdinalBlocks left right).comp
      ((SSet.stdSimplex.asOrderHom z.1).prod (SSet.stdSimplex.asOrderHom z.2)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply SSet.stdSimplex.ext
    intro i
    rfl

/-- Send the two sides of a standard simplex cylinder to the chosen ordinal blocks of
the join. -/
noncomputable def cylinderToJoinBlocks {n p q : ℕ} (left : ⦋n⦌ ⟶ ⦋p⦌)
    (right : ⦋n⦌ ⟶ ⦋q⦌) : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) ⟶ simplicialJoin Δ[p] Δ[q] :=
  cylinderToOrdinalBlocks left right ≫ (simplicialJoinStdIso p q).inv

/-- The actual lower endpoint is the left block of the join. -/
theorem leftCylinderEndpoint_zero_cylinderToJoinBlocks {n p q : ℕ}
    (left : ⦋n⦌ ⟶ ⦋p⦌) (right : ⦋n⦌ ⟶ ⦋q⦌) :
    leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ cylinderToJoinBlocks left right =
      SSet.stdSimplex.map left ≫ simplicialJoinInl Δ[p] Δ[q] := by
  apply (cancel_mono (simplicialJoinStdIso p q).hom).1
  simp only [cylinderToJoinBlocks, Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro i
  change (cylinderOrdinalBlocks left right) (0, z i) =
    (inl' ⦋p⦌ ⦋q⦌).toOrderHom (left.toOrderHom (z i))
  rfl

/-- The actual upper endpoint is the right block of the join. -/
theorem leftCylinderEndpoint_one_cylinderToJoinBlocks {n p q : ℕ}
    (left : ⦋n⦌ ⟶ ⦋p⦌) (right : ⦋n⦌ ⟶ ⦋q⦌) :
    leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ cylinderToJoinBlocks left right =
      SSet.stdSimplex.map right ≫ simplicialJoinInr Δ[p] Δ[q] := by
  apply (cancel_mono (simplicialJoinStdIso p q).hom).1
  simp only [cylinderToJoinBlocks, Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro i
  change (cylinderOrdinalBlocks left right) (1, z i) =
    (inr' ⦋p⦌ ⦋q⦌).toOrderHom (right.toOrderHom (z i))
  rfl

/-- Precomposition on the base of the cylinder precomposes both block maps. -/
theorem cylinderToJoinBlocks_precomp {m n p q : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (left : ⦋n⦌ ⟶ ⦋p⦌) (right : ⦋n⦌ ⟶ ⦋q⦌) :
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f) ≫ cylinderToJoinBlocks left right =
      cylinderToJoinBlocks (f ≫ left) (f ≫ right) := by
  apply (cancel_mono (simplicialJoinStdIso p q).hom).1
  simp only [cylinderToJoinBlocks, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply SSet.hom_ext
  rintro ⟨⟨d⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro i
  change (cylinderOrdinalBlocks left right) (z.1 i, f.toOrderHom (z.2 i)) =
    (cylinderOrdinalBlocks (f ≫ left) (f ≫ right)) (z.1 i, z.2 i)
  rfl

/-- Postcomposition by maps of the join factors postcomposes the two block maps. -/
theorem cylinderToJoinBlocks_postcomp {n p q p' q' : ℕ} (left : ⦋n⦌ ⟶ ⦋p⦌)
    (right : ⦋n⦌ ⟶ ⦋q⦌) (f : ⦋p⦌ ⟶ ⦋p'⦌) (g : ⦋q⦌ ⟶ ⦋q'⦌) :
    cylinderToJoinBlocks.{u} left right ≫
        simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ SSet.stdSimplex.map g) =
      cylinderToJoinBlocks (left ≫ f) (right ≫ g) := by
  apply (cancel_mono (simplicialJoinStdIso p' q').hom).1
  simp only [cylinderToJoinBlocks, Category.assoc, simplicialJoinStdIso_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hl : inl' ⦋p⦌ ⦋q⦌ ≫ tensorHomOf f g = f ≫ inl' ⦋p'⦌ ⦋q'⦌ :=
    inl_comp_tensorHom (x₁ := .of ⦋p⦌) (y₁ := .of ⦋p'⦌) (x₂ := .of ⦋q⦌) (y₂ := .of ⦋q'⦌) f g
  have hr : inr' ⦋p⦌ ⦋q⦌ ≫ tensorHomOf f g = g ≫ inr' ⦋p'⦌ ⦋q'⦌ :=
    inr_comp_tensorHom (x₁ := .of ⦋p⦌) (y₁ := .of ⦋p'⦌) (x₂ := .of ⦋q⦌) (y₂ := .of ⦋q'⦌) f g
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro i
  change (tensorHomOf f g).toOrderHom ((cylinderOrdinalBlocks left right) (z.1 i, z.2 i)) =
    (cylinderOrdinalBlocks (left ≫ f) (right ≫ g)) (z.1 i, z.2 i)
  by_cases hz : z.1 i = 0
  · simpa only [cylinderOrdinalBlocks, OrderHom.coe_mk, hz, ite_true, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] using
      congrArg (fun a ↦ a.toOrderHom (left.toOrderHom (z.2 i))) hl
  · simpa only [cylinderOrdinalBlocks, OrderHom.coe_mk, hz, ite_false, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] using
      congrArg (fun a ↦ a.toOrderHom (right.toOrderHom (z.2 i))) hr

/-- Collapse the upper side of the cylinder onto an appended point. -/
noncomputable def cylinderToSuffixPointJoin (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ Δ[n]) ⟶ simplicialJoin Δ[n] Δ[0] :=
  cylinderToJoinBlocks (𝟙 ⦋n⦌) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)

/-- Collapse the lower side of the cylinder onto a prepended point. -/
noncomputable def cylinderToPrefixPointJoin (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ Δ[n]) ⟶ simplicialJoin Δ[0] Δ[n] :=
  cylinderToJoinBlocks (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (𝟙 ⦋n⦌)

/-- The two endpoints of the actual collapse to the suffixed join. -/
theorem cylinderToSuffixPointJoin_endpoints (n : ℕ) :
    (leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ cylinderToSuffixPointJoin n =
      simplicialJoinInl Δ[n] Δ[0]) ∧
    (leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ cylinderToSuffixPointJoin n =
      SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ simplicialJoinInr Δ[n] Δ[0]) := by
  exact ⟨by simp [cylinderToSuffixPointJoin, leftCylinderEndpoint_zero_cylinderToJoinBlocks],
    leftCylinderEndpoint_one_cylinderToJoinBlocks _ _⟩

/-- The two endpoints of the actual collapse to the prefixed join. -/
theorem cylinderToPrefixPointJoin_endpoints (n : ℕ) :
    (leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ cylinderToPrefixPointJoin n =
      SSet.stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ simplicialJoinInl Δ[0] Δ[n]) ∧
    (leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ cylinderToPrefixPointJoin n =
      simplicialJoinInr Δ[0] Δ[n]) := by
  exact ⟨leftCylinderEndpoint_zero_cylinderToJoinBlocks _ _,
    by simp [cylinderToPrefixPointJoin, leftCylinderEndpoint_one_cylinderToJoinBlocks]⟩

/-- The suffixed join collapse is natural in the simplex. -/
theorem cylinderToSuffixPointJoin_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f) ≫ cylinderToSuffixPointJoin n =
      cylinderToSuffixPointJoin m ≫
        simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  unfold cylinderToSuffixPointJoin
  rw [cylinderToJoinBlocks_precomp, ← SSet.stdSimplex.map_id ⦋0⦌, cylinderToJoinBlocks_postcomp]
  simp only [Category.comp_id, Category.id_comp]
  congr 1

/-- The prefixed join collapse is natural in the simplex. -/
theorem cylinderToPrefixPointJoin_naturality {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f) ≫ cylinderToPrefixPointJoin n =
      cylinderToPrefixPointJoin m ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.map f) := by
  unfold cylinderToPrefixPointJoin
  rw [cylinderToJoinBlocks_precomp, ← SSet.stdSimplex.map_id ⦋0⦌, cylinderToJoinBlocks_postcomp]
  simp only [Category.comp_id, Category.id_comp]
  congr 1

end LeanFormalizations.Quasicategories
