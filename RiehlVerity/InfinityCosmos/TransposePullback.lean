module

public import RiehlVerity.InfinityCosmos.DiagramRestriction
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryRepresentables
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Transpose of a family of pullback squares

[Elements, Definition 4.3.8 and Exercise 4.3.vi](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=132),
printed pp. 111 and 118. Use the cospan restriction from the actual product
of intervals and the absolute right lifting with identity cell. Transposing
interchanges the two legs at their common codomain. The induced involutions
on both diagram objects preserve and reflect the factorization bijections.

The assignment of the two edges agrees with the Book
[productSquareCospan equations][book]. The horn symmetry uses the same
pushout as [UniversalColimits][swap]. The argument here works in arbitrary
cosmoi and does not invoke limit detection in a particular model.

Mathlib [outer horn pushout](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean)
by Joël Riou and Nick Ward (copyright 2025 Joël Riou),
[adhesive unions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adhesive/Basic.lean#L430)
by Andrew Yang and Jack McKoen (copyright 2022 Andrew Yang),
[bicategorical whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L338-L393)
by Yuma Mizuno (copyright 2021). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.

[book]: https://github.com/higher-category-formalization/higher-topos-theory/blob/eeaa357c8275d90eaea4c638c414d7d46e9d4ec3/HigherToposTheory/Chapter6/ArrowPullbacks.lean#L187-L207
[swap]: https://github.com/higher-category-formalization/higher-topos-theory/blob/eeaa357c8275d90eaea4c638c414d7d46e9d4ec3/HigherToposTheory/Chapter6/UniversalColimits.lean#L777-L791
-/

@[expose] public section

open CategoryTheory SimplicialCategory Bicategory SSet CartesianMonoidalCategory
open scoped Simplicial MonoidalCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.TransposePullback

open HomotopyTwoCategory DiagramLimits AbsoluteLifting

noncomputable section

local notation "col" => lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])

/-- Bottom row followed by right column in the order 02, 12 of the cospan. -/
def cospan : (Λ[2, 2] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1] :=
  horn₂₂.isPushout.desc SSet.ι₁ col (by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [Category.assoc, ι₁_fst, ι₁_snd, lift_fst, lift_snd, Category.comp_id,
        stdSimplex.δ_zero_eq_const, SSet.comp_const])

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    (A : C) {X : C}

/-- Definition 4.3.8 for any parameter X. The 2-cell is the identity of the
restricted family, with the whole square as the lift. -/
def IsPullbackFamily (d : of X ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A) : Prop :=
  Nonempty (RightLift.IsAbsKan (RightLift.mk d (𝟙 (d ≫ restriction K A cospan))))
section Test

variable {M : Type*} [Bicategory M] {B D E Y T : M}

/-- Right whiskering gives a bijection on the indicated hom-set. -/
def test (r : B ⟶ D) (k b : Y ⟶ B) :=
  Function.Bijective (fun β : k ⟶ b ↦ β ▷ r)

/-- Test a composite by successive whiskering, up to associators. -/
theorem test_comp (r : B ⟶ D) (s : D ⟶ E) (k b : Y ⟶ B) :
    test (r ≫ s) k b ↔
    Function.Bijective ((fun γ : k ≫ r ⟶ b ≫ r ↦ γ ▷ s) ∘ (fun β : k ⟶ b ↦ β ▷ r)) := by
  have w : (fun β : k ⟶ b ↦ β ▷ (r ≫ s)) =
      (Iso.homCongr (α_ k r s) (α_ b r s)) ∘
        ((fun γ : k ≫ r ⟶ b ≫ r ↦ γ ▷ s) ∘ (fun β : k ⟶ b ↦ β ▷ r)) := by
    funext β
    exact whiskerRight_comp β r s
  unfold test
  rw [w]
  exact (Equiv.bijective _).of_comp_iff' _

/-- An identity-cell lift is absolute precisely when right whiskering induces
bijections into every reindexed lift. -/
theorem identityLift_iff (r : B ⟶ D) (d : T ⟶ B) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk d (𝟙 (d ≫ r)))) ↔
      ∀ (Z : M) (h : Z ⟶ T) (k : Z ⟶ B),
        Function.Bijective (fun β : k ⟶ h ≫ d ↦ β ▷ r) := by
  rw [isAbsKan_iff_bijective_rightFactor]
  refine forall_congr' fun Z ↦ forall_congr' fun h ↦ forall_congr' fun k ↦ ?_
  have w : rightFactor (RightLift.mk d (𝟙 (d ≫ r))) h k =
      (Iso.homCongr (Iso.refl (k ≫ r)) (α_ h d r)) ∘
        (fun β : k ⟶ h ≫ d ↦ β ▷ r) := by
    funext β
    simp [rightFactor, Iso.homCongr_apply]
    change β ▷ r ≫ (α_ h d r).hom ≫ h ◁ 𝟙 (d ≫ r) = _
    rw [whiskerLeft_id, Category.comp_id]
  rw [w]
  exact (Equiv.bijective _).of_comp_iff' _

private theorem stable [Strict M] (r : B ⟶ D) (s : B ⟶ B) (t : D ⟶ D)
    (hs : s ≫ s = 𝟙 B) (w : s ≫ r = r ≫ t)
    (ps : ∀ Z : M, (postcomp Z s).FullyFaithful)
    (pt : ∀ Z : M, (postcomp Z t).FullyFaithful)
    (d : T ⟶ B) (H : Nonempty (RightLift.IsAbsKan (RightLift.mk d (𝟙 (d ≫ r))))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (d ≫ s) (𝟙 ((d ≫ s) ≫ r)))) := by
  apply (identityLift_iff _ _).mpr
  intro Z h k
  let x := k ≫ s
  let b := h ≫ d
  have a : test (r ≫ t) x b := (test_comp r t x b).mpr
    (((pt Z).map_bijective (x ≫ r) (b ≫ r)).comp ((identityLift_iff _ _).mp H Z h x))
  rw [← w] at a
  have q : test r (x ≫ s) (b ≫ s) :=
    (((ps Z).map_bijective x b).of_comp_iff _).mp ((test_comp s r x b).mp a)
  dsimp only [x, b] at q
  rwa [Strict.assoc, hs, Strict.comp_id, Strict.assoc] at q

end Test
section Cospan

open horn₂₂

/-- Edge 02 is the row at height one. -/
theorem row : ι₀₂ ≫ cospan.{v} = SSet.ι₁ := isPushout.inl_desc _ _ _

/-- Edge 12 is the column at horizontal coordinate one. -/
theorem column : ι₁₂ ≫ cospan.{v} = col := isPushout.inr_desc _ _ _

private theorem corner :
    IsPullback (stdSimplex.{v}.δ (0 : Fin 2)) (stdSimplex.δ 0) SSet.ι₁ col := by
  have w : stdSimplex.{v}.δ (0 : Fin 2) ≫ SSet.ι₁ = stdSimplex.δ 0 ≫ col := by
    rw [← row, ← column, ← Category.assoc, isPushout.w, Category.assoc]
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk w
    (fun s ↦ stdSimplex.isTerminalObj₀.from s.pt) ?_ ?_ ?_)
  · intro s
    have h := congrArg (· ≫ fst Δ[1] Δ[1]) s.condition
    simp only [Category.assoc, SSet.ι₁_fst, Category.comp_id, lift_fst, SSet.comp_const] at h
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    exact h.symm
  · intro s
    have h := congrArg (· ≫ snd Δ[1] Δ[1]) s.condition
    simp only [Category.assoc, SSet.ι₁_snd, Category.comp_id, lift_snd, SSet.comp_const] at h
    rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    exact h
  · exact fun _ _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The two legs form a subobject of the actual product square. -/
theorem mono : Mono cospan.{v} := by
  have hr : Mono (SSet.ι₁ (X := (Δ[1] : SSet.{v}))) := mono_of_mono_fac (SSet.ι₁_fst _)
  have hc : Mono (col : (Δ[1] : SSet.{v}) ⟶ Δ[1] ⊗ Δ[1]) :=
    mono_of_mono_fac (lift_snd _ _)
  exact horn₂₂.isPushout.{v}.desc_mono_of_isPullback corner.{v}

private def swap : (Λ[2, 2] : SSet.{v}) ⟶ Λ[2, 2] :=
  isPushout.desc ι₁₂ ι₀₂ isPushout.w.symm

private theorem swap_swap : swap.{v} ≫ swap = 𝟙 _ := by
  unfold swap
  apply isPushout.hom_ext <;>
    rw [← Category.assoc] <;>
    simp only [isPushout.inl_desc, isPushout.inr_desc, Category.comp_id]

private theorem square : swap.{v} ≫ cospan = cospan ≫ (β_ Δ[1] Δ[1]).hom := by
  apply isPushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, row]
    unfold swap
    rw [isPushout.inl_desc, column]
    rfl
  · rw [← Category.assoc, ← Category.assoc, column]
    unfold swap
    rw [isPushout.inr_desc, row]
    rfl

end Cospan
local notation "S" => restriction K A (Iso.hom (β_ Δ[1] Δ[1]))

/-- The involution on the product induces an involution on any family. -/
theorem twice (d : of X ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A) :
    (d ≫ S) ≫ S = d := by
  rw [Strict.assoc, ← restriction_comp, SymmetricCategory.symmetry, restriction_id,
    Strict.comp_id]

private def ff {B : C} (s : of B ⟶ of B) (h : s ≫ s = 𝟙 _) (Z : HomotopyTwoCategory C) :
    (postcomp Z s).FullyFaithful := by
  let u : B ⟶ B := s
  have : IsIso u := ⟨u, h, h⟩
  let := isEquivalence_postcomp K (IsRepresentableEquivalence.of_isIso u) Z
  exact Functor.FullyFaithful.ofFullyFaithful (postcomp Z (ofHom u))

private theorem forward (d : of X ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A)
    (h : IsPullbackFamily K A d) : IsPullbackFamily K A (d ≫ S) := by
  have hs : S ≫ S = 𝟙 _ := by
    rw [← restriction_comp, SymmetricCategory.symmetry, restriction_id]
  have ht : restriction K A swap ≫ restriction K A swap = 𝟙 _ := by
    rw [← restriction_comp, swap_swap, restriction_id]
  have w : S ≫ restriction K A cospan = restriction K A cospan ≫ restriction K A swap := by
    rw [← restriction_comp, ← restriction_comp, square]
  exact stable _ _ _ hs w (ff K _ hs) (ff K _ ht) d h

/-- Elements 4.3.vi. A family consists of pullback squares if and only if
its transpose does, without assuming all pullbacks exist. -/
theorem transpose (d : of X ⟶ diagrams K (Δ[1] ⊗ Δ[1]) A) :
    IsPullbackFamily K A d ↔ IsPullbackFamily K A (d ≫ S) := by
  refine ⟨forward K A d, fun h ↦ ?_⟩
  exact (twice K A d) ▸ forward K A (d ≫ S) h

end

end LeanFormalizations.InfinityCosmos.TransposePullback
