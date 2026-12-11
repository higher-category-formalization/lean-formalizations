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

private def suffixSectionFirst (n : ℕ) : Fin (n + 2) →o Fin 2 where
  toFun i := if i.val ≤ n then 0 else 1
  monotone' := by
    intro i j hij
    simp only [Fin.le_def] at hij
    dsimp only
    split <;> split <;> simp_all
    omega

private def suffixSectionSecond (n : ℕ) : Fin (n + 2) →o Fin (n + 1) where
  toFun i := ⟨min i.val n, by omega⟩
  monotone' := fun _ _ h ↦ min_le_min_right n h

private def prefixSectionFirst (n : ℕ) : Fin (0 + n + 2) →o Fin 2 where
  toFun i := if i.val = 0 then 0 else 1
  monotone' := by
    intro i j hij
    simp only [Fin.le_def] at hij
    dsimp only
    split <;> split <;> simp_all

private def prefixSectionSecond (n : ℕ) : Fin (0 + n + 2) →o Fin (n + 1) where
  toFun i := ⟨i.val - 1, by have := i.isLt; omega⟩
  monotone' := fun _ _ h ↦ Nat.sub_le_sub_right h 1

private def cylinderOrdinalSection {d n : ℕ}
    (a : Fin (d + 1) →o Fin 2) (b : Fin (d + 1) →o Fin (n + 1)) :
    Δ[d] ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[n] :=
  CartesianMonoidalCategory.lift (SSet.stdSimplex.map (SimplexCategory.mkHom a))
    (SSet.stdSimplex.map (SimplexCategory.mkHom b))

private theorem cylinderOrdinalSection_comp {n p q : ℕ}
    (a : Fin (p + q + 2) →o Fin 2) (b : Fin (p + q + 2) →o Fin (n + 1))
    (left : ⦋n⦌ ⟶ ⦋p⦌) (right : ⦋n⦌ ⟶ ⦋q⦌)
    (h : ∀ i, cylinderOrdinalBlocks left right (a i, b i) = i) :
    cylinderOrdinalSection a b ≫ cylinderToOrdinalBlocks left right = 𝟙 (Δ[p + q + 1] : SSet.{u}) := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply SSet.stdSimplex.ext
  intro j
  exact h (z j)

private theorem cylinderOrdinalBlocks_apply_zero {n p q : ℕ}
    (left : ⦋n⦌ ⟶ ⦋p⦌) (right : ⦋n⦌ ⟶ ⦋q⦌) (a : Fin 2) (b : Fin (n + 1))
    (ha : a = 0) : cylinderOrdinalBlocks left right (a, b) =
    (inl' ⦋p⦌ ⦋q⦌).toOrderHom (left.toOrderHom b) := by
  change (if a = 0 then (inl' ⦋p⦌ ⦋q⦌).toOrderHom (left.toOrderHom b)
    else (inr' ⦋p⦌ ⦋q⦌).toOrderHom (right.toOrderHom b)) = _
  rw [ite_eq_left ha]

private theorem cylinderOrdinalBlocks_apply_nonzero {n p q : ℕ}
    (left : ⦋n⦌ ⟶ ⦋p⦌) (right : ⦋n⦌ ⟶ ⦋q⦌) (a : Fin 2) (b : Fin (n + 1))
    (ha : a ≠ 0) : cylinderOrdinalBlocks left right (a, b) =
    (inr' ⦋p⦌ ⦋q⦌).toOrderHom (right.toOrderHom b) := by
  change (if a = 0 then (inl' ⦋p⦌ ⦋q⦌).toOrderHom (left.toOrderHom b)
    else (inr' ⦋p⦌ ⦋q⦌).toOrderHom (right.toOrderHom b)) = _
  rw [ite_eq_right ha]

/-- The actual cylinder collapse onto the suffix point join is a split epimorphism. -/
theorem isSplitEpi_cylinderToSuffixPointJoin (n : ℕ) :
    IsSplitEpi (cylinderToSuffixPointJoin.{u} n) := by
  let sec := cylinderOrdinalSection (suffixSectionFirst n) (suffixSectionSecond n)
  let left : ⦋n⦌ ⟶ ⦋n⦌ := 𝟙 _
  let right : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  have h : sec ≫ cylinderToOrdinalBlocks left right = 𝟙 (Δ[n + 1] : SSet.{u}) := by
    apply cylinderOrdinalSection_comp (p := n) (q := 0)
    intro i
    by_cases hi : i.val ≤ n
    · have hfirst : suffixSectionFirst n i = 0 := by
        change (if i.val ≤ n then (0 : Fin 2) else 1) = 0
        rw [ite_eq_left hi]
      rw [cylinderOrdinalBlocks_apply_zero _ _ _ _ hfirst, inl'_eval]
      apply Fin.ext
      exact min_eq_left hi
    · have hfirst : suffixSectionFirst n i ≠ 0 := by
        change (if i.val ≤ n then (0 : Fin 2) else 1) ≠ 0
        rw [ite_eq_right hi]
        decide
      rw [cylinderOrdinalBlocks_apply_nonzero _ _ _ _ hfirst, inr'_eval]
      apply Fin.ext
      change n + 1 = i.val
      have := i.isLt
      omega
  apply IsSplitEpi.mk'
  refine ⟨(simplicialJoinStdIso n 0).hom ≫ sec, ?_⟩
  change ((simplicialJoinStdIso n 0).hom ≫ sec) ≫
    (cylinderToOrdinalBlocks left right ≫ (simplicialJoinStdIso n 0).inv) = _
  rw [Category.assoc, reassoc_of% h, Iso.hom_inv_id]

/-- The actual cylinder collapse onto the prefix point join is a split epimorphism. -/
theorem isSplitEpi_cylinderToPrefixPointJoin (n : ℕ) :
    IsSplitEpi (cylinderToPrefixPointJoin.{u} n) := by
  let sec := cylinderOrdinalSection (prefixSectionFirst n) (prefixSectionSecond n)
  let left : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  let right : ⦋n⦌ ⟶ ⦋n⦌ := 𝟙 _
  have h : sec ≫ cylinderToOrdinalBlocks left right = 𝟙 (Δ[0 + n + 1] : SSet.{u}) := by
    apply cylinderOrdinalSection_comp (p := 0) (q := n)
    intro i
    by_cases hi : i.val = 0
    · have hfirst : prefixSectionFirst n i = 0 := by
        change (if i.val = 0 then (0 : Fin 2) else 1) = 0
        rw [ite_eq_left hi]
      rw [cylinderOrdinalBlocks_apply_zero _ _ _ _ hfirst, inl'_eval]
      apply Fin.ext
      exact hi.symm
    · have hfirst : prefixSectionFirst n i ≠ 0 := by
        change (if i.val = 0 then (0 : Fin 2) else 1) ≠ 0
        rw [ite_eq_right hi]
        decide
      rw [cylinderOrdinalBlocks_apply_nonzero _ _ _ _ hfirst, inr'_eval]
      apply Fin.ext
      change 1 + (i.val - 1) = i.val
      omega
  apply IsSplitEpi.mk'
  refine ⟨(simplicialJoinStdIso 0 n).hom ≫ sec, ?_⟩
  change ((simplicialJoinStdIso 0 n).hom ≫ sec) ≫
    (cylinderToOrdinalBlocks left right ≫ (simplicialJoinStdIso 0 n).inv) = _
  rw [Category.assoc, reassoc_of% h, Iso.hom_inv_id]

end LeanFormalizations.Quasicategories
