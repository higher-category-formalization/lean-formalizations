/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The two-pushout construction, its functoriality and projection, and the proofs
of the endpoint pullbacks are adapted from Dharmavati213's Book files:
https://github.com/higher-category-formalization/higher-topos-theory/blob/a87f8a6609062cf6a86f840bc2caaa337454a0e0/HigherToposTheory/Chapter4/FatJoin.lean
https://github.com/higher-category-formalization/higher-topos-theory/blob/bb35dd1a19dd34ca85f3b8199cea36ba4331661e/HigherToposTheory/Chapter4/FatJoinFibres.lean

The endpoint arguments reuse Keima Akasaka's `endpoint`, `endpoints_ne`,
`factor_of_simplices`, `mono_inl` and `mono_inr`, and ochachacha's
`isPullback_of_endpoint_factorization` in `SimplicialJoinQuasicategory.lean`.
These portions retain their Apache-2.0 terms. See LICENSE-APACHE.
-/
module

public import LeanFormalizations.Quasicategories.JoinEndpointAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The fat join and its comparison over the interval

[Cisinski 4.2.1–2, pp. 144–145](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=160)
and [HTT Definition 4.2.1.1, pp. 239–240](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=257).
Glue the two cylinder ends along the product projections. The ordinary join's
universal property over the interval defines the comparison on the cylinder
and proves its uniqueness on the fat join.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

section Definition

variable (X Y : SSet.{u})

/-- The first gluing `X ⨿_{X × Y × {0}} (X × Y × Δ¹)` in HTT Definition 4.2.1.1. -/
abbrev fatJoinLower : SSet.{u} :=
  pushout (SSet.ι₀ : X ⊗ Y ⟶ (X ⊗ Y) ⊗ Δ[1]) (fst X Y)

/-- The upper end `X × Y × {1}` of the cylinder in the first gluing. -/
@[expose]
def fatJoinUpperEnd : X ⊗ Y ⟶ fatJoinLower X Y :=
  SSet.ι₁ ≫ pushout.inl _ _

/-- **HTT Definition 4.2.1.1.** The fat join
`X ⋄ Y = X ⨿_{X × Y × {0}} (X × Y × Δ¹) ⨿_{X × Y × {1}} Y`. -/
abbrev fatJoin : SSet.{u} :=
  pushout (fatJoinUpperEnd X Y) (snd X Y)

/-- The inclusion `X ⟶ X ⋄ Y`. -/
@[expose]
def fatJoinInl : X ⟶ fatJoin X Y :=
  pushout.inr _ _ ≫ pushout.inl _ _

/-- The inclusion `X × Y × Δ¹ ⟶ X ⋄ Y` of the cylinder. -/
@[expose]
def fatJoinCylinder : (X ⊗ Y) ⊗ Δ[1] ⟶ fatJoin X Y :=
  pushout.inl _ _ ≫ pushout.inl _ _

/-- The inclusion `Y ⟶ X ⋄ Y`. -/
@[expose]
def fatJoinInr : Y ⟶ fatJoin X Y :=
  pushout.inr _ _

/-- The lower end of the cylinder is glued to `X`. -/
@[reassoc]
theorem ι₀_fatJoinCylinder : SSet.ι₀ ≫ fatJoinCylinder X Y = fst X Y ≫ fatJoinInl X Y := by
  simp only [fatJoinCylinder, fatJoinInl]
  rw [← Category.assoc, pushout.condition, Category.assoc]

/-- The upper end of the cylinder is glued to `Y`. -/
@[reassoc]
theorem ι₁_fatJoinCylinder : SSet.ι₁ ≫ fatJoinCylinder X Y = snd X Y ≫ fatJoinInr X Y :=
  (Category.assoc _ _ _).symm.trans pushout.condition

variable {X Y}

/-- The universal property of the three-piece pushout `X ⋄ Y`. -/
def fatJoin.desc {Z : SSet.{u}} (a : X ⟶ Z) (c : (X ⊗ Y) ⊗ Δ[1] ⟶ Z) (b : Y ⟶ Z)
    (h₀ : SSet.ι₀ ≫ c = fst X Y ≫ a) (h₁ : SSet.ι₁ ≫ c = snd X Y ≫ b) : fatJoin X Y ⟶ Z :=
  pushout.desc (pushout.desc c a h₀) b (by
    rw [fatJoinUpperEnd, Category.assoc, pushout.inl_desc, h₁])

section Desc

variable {Z : SSet.{u}} (a : X ⟶ Z) (c : (X ⊗ Y) ⊗ Δ[1] ⟶ Z) (b : Y ⟶ Z)
  (h₀ : SSet.ι₀ ≫ c = fst X Y ≫ a) (h₁ : SSet.ι₁ ≫ c = snd X Y ≫ b)

@[reassoc (attr := simp)]
theorem fatJoin.inl_desc : fatJoinInl X Y ≫ fatJoin.desc a c b h₀ h₁ = a := by
  simp [fatJoinInl, fatJoin.desc]

@[reassoc (attr := simp)]
theorem fatJoin.cylinder_desc : fatJoinCylinder X Y ≫ fatJoin.desc a c b h₀ h₁ = c := by
  simp [fatJoinCylinder, fatJoin.desc]

@[reassoc (attr := simp)]
theorem fatJoin.inr_desc : fatJoinInr X Y ≫ fatJoin.desc a c b h₀ h₁ = b := by
  simp [fatJoinInr, fatJoin.desc]

end Desc

/-- Maps out of `X ⋄ Y` are determined by their restrictions to the three pieces.

Since `fatJoin` is an `abbrev`, the `ext` tactic picks `pushout.hom_ext` and produces nested
pushout goals. Apply `fatJoin.hom_ext` explicitly instead. -/
theorem fatJoin.hom_ext {Z : SSet.{u}} {φ ψ : fatJoin X Y ⟶ Z}
    (hl : fatJoinInl X Y ≫ φ = fatJoinInl X Y ≫ ψ)
    (hc : fatJoinCylinder X Y ≫ φ = fatJoinCylinder X Y ≫ ψ)
    (hr : fatJoinInr X Y ≫ φ = fatJoinInr X Y ≫ ψ) : φ = ψ := by
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · simpa only [fatJoinCylinder, Category.assoc] using hc
    · simpa only [fatJoinInl, Category.assoc] using hl
  · exact hr

end Definition

section Functoriality

variable {X Y X' Y' X'' Y'' : SSet.{u}}

/-- The first gluing is functorial in both factors. -/
@[expose]
def fatJoinLower.map (f : X ⟶ X') (g : Y ⟶ Y') : fatJoinLower X Y ⟶ fatJoinLower X' Y' :=
  pushout.map _ _ _ _ ((f ⊗ₘ g) ▷ Δ[1]) f (f ⊗ₘ g) (SSet.ι₀_comp _)
    (CartesianMonoidalCategory.tensorHom_fst f g).symm

/-- The first gluing map preserves the upper end of the cylinder. -/
@[reassoc]
theorem fatJoinUpperEnd_map (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoinUpperEnd X Y ≫ fatJoinLower.map f g = (f ⊗ₘ g) ≫ fatJoinUpperEnd X' Y' := by
  simp [fatJoinUpperEnd, fatJoinLower.map]

/-- **Functoriality of the fat join.** -/
@[expose]
def fatJoin.map (f : X ⟶ X') (g : Y ⟶ Y') : fatJoin X Y ⟶ fatJoin X' Y' :=
  pushout.map _ _ _ _ (fatJoinLower.map f g) g (f ⊗ₘ g) (fatJoinUpperEnd_map f g)
    (CartesianMonoidalCategory.tensorHom_snd f g).symm

@[reassoc (attr := simp)]
theorem fatJoin.inl_map (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoinInl X Y ≫ fatJoin.map f g = f ≫ fatJoinInl X' Y' := by
  simp [fatJoinInl, fatJoin.map, fatJoinLower.map]

@[reassoc (attr := simp)]
theorem fatJoin.cylinder_map (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoinCylinder X Y ≫ fatJoin.map f g = ((f ⊗ₘ g) ▷ Δ[1]) ≫ fatJoinCylinder X' Y' := by
  simp [fatJoinCylinder, fatJoin.map, fatJoinLower.map]

@[reassoc (attr := simp)]
theorem fatJoin.inr_map (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoinInr X Y ≫ fatJoin.map f g = g ≫ fatJoinInr X' Y' := by
  simp [fatJoinInr, fatJoin.map]

@[simp]
theorem fatJoin.map_id (X Y : SSet.{u}) : fatJoin.map (𝟙 X) (𝟙 Y) = 𝟙 (fatJoin X Y) := by
  apply fatJoin.hom_ext <;> simp

@[reassoc]
theorem fatJoin.map_comp (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    fatJoin.map (f ≫ f') (g ≫ g') = fatJoin.map f g ≫ fatJoin.map f' g' := by
  apply fatJoin.hom_ext
  · simp
  · rw [fatJoin.cylinder_map, fatJoin.cylinder_map_assoc, fatJoin.cylinder_map,
      ← comp_whiskerRight_assoc, tensorHom_comp_tensorHom]
  · simp

/-- The fat joins of a pair of maps with identities commute. -/
@[reassoc]
theorem fatJoin.map_comm (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map f (𝟙 Y) ≫ fatJoin.map (𝟙 X') g = fatJoin.map (𝟙 X) g ≫ fatJoin.map f (𝟙 Y') := by
  rw [← fatJoin.map_comp, ← fatJoin.map_comp, Category.comp_id, Category.id_comp,
    Category.id_comp, Category.comp_id]

/-- The fat join as a functor of both factors. -/
@[expose, simps]
def fatJoinBifunctor : SSet.{u} × SSet.{u} ⥤ SSet.{u} where
  obj p := fatJoin p.1 p.2
  map φ := fatJoin.map φ.1 φ.2
  map_id p := fatJoin.map_id p.1 p.2
  map_comp φ ψ := fatJoin.map_comp φ.1 φ.2 ψ.1 ψ.2

end Functoriality
/-- **The projection `p : X ⋄ Y ⟶ Δ¹`** of HTT p. 240: constant at the vertex `0` on `X`,
constant at the vertex `1` on `Y`, and the projection to `Δ¹` on the cylinder `X × Y × Δ¹`. -/
def fatJoinProjection (X Y : SSet.{u}) : fatJoin X Y ⟶ Δ[1] :=
  fatJoin.desc (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0)) (snd _ _)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1)) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem fatJoinInl_projection (X Y : SSet.{u}) :
    fatJoinInl X Y ≫ fatJoinProjection X Y = SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) :=
  fatJoin.inl_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem fatJoinCylinder_projection (X Y : SSet.{u}) :
    fatJoinCylinder X Y ≫ fatJoinProjection X Y = snd _ _ :=
  fatJoin.cylinder_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem fatJoinInr_projection (X Y : SSet.{u}) :
    fatJoinInr X Y ≫ fatJoinProjection X Y = SSet.const (SSet.stdSimplex.obj₀Equiv.{u}.symm 1) :=
  fatJoin.inr_desc _ _ _ _ _

section Comparison

private abbrev toPoint (A : SSet.{u}) : A ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from A

private theorem cylinderEndpoint_isPullback (A : SSet.{u})
    (v : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (j : A ⟶ A ⊗ Δ[1])
    (hfst : j ≫ fst A Δ[1] = 𝟙 A) (hsnd : j ≫ snd A Δ[1] = toPoint A ≫ v) :
    IsPullback j (toPoint A) (snd A Δ[1]) v := by
  let : Mono j := mono_of_mono_fac hfst
  refine isPullback_of_endpoint_factorization hsnd fun s ↦ ⟨s.fst ≫ fst _ _, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, hfst, Category.comp_id]
  · rw [Category.assoc, hsnd, s.condition, ← Category.assoc]
    exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem exists_fatJoinCylinderComparison (X Y : SSet.{u}) :
    ∃ c : (X ⊗ Y) ⊗ Δ[1] ⟶ simplicialJoin X Y,
      c ≫ simplicialJoinColor X Y = snd _ _ ∧
      SSet.ι₀ ≫ c = fst X Y ≫ simplicialJoinInl X Y ∧
      SSet.ι₁ ≫ c = snd X Y ≫ simplicialJoinInr X Y := by
  let h₀ := cylinderEndpoint_isPullback (X ⊗ Y) (stdSimplex.δ (1 : Fin 2)) SSet.ι₀
    (SSet.ι₀_fst _) (by rw [SSet.ι₀_snd, stdSimplex.δ_one_eq_const, SSet.comp_const])
  let h₁ := cylinderEndpoint_isPullback (X ⊗ Y) (stdSimplex.δ (0 : Fin 2)) SSet.ι₁
    (SSet.ι₁_fst _) (by rw [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const, SSet.comp_const])
  obtain ⟨c, ⟨hc, hl, hr⟩, _⟩ := JoinEndpoint.existsUnique_joinMap
    (snd (X ⊗ Y) Δ[1]) (h₀.isoPullback.inv ≫ fst X Y) (h₁.isoPullback.inv ≫ snd X Y)
  refine ⟨c, hc, ?_, ?_⟩
  · rw [← h₀.isoPullback_hom_fst, Category.assoc, hl, ← Category.assoc,
      ← Category.assoc, h₀.isoPullback.hom_inv_id, Category.id_comp]
  · rw [← h₁.isoPullback_hom_fst, Category.assoc, hr, ← Category.assoc,
      ← Category.assoc, h₁.isoPullback.hom_inv_id, Category.id_comp]

/-- The actual cylinder map over the interval, extending the two projections
to the corresponding summands of the ordinary join. -/
def fatJoinCylinderComparison (X Y : SSet.{u}) : (X ⊗ Y) ⊗ Δ[1] ⟶ simplicialJoin X Y :=
  (exists_fatJoinCylinderComparison X Y).choose

@[reassoc]
theorem fatJoinCylinderComparison_color (X Y : SSet.{u}) :
    fatJoinCylinderComparison X Y ≫ simplicialJoinColor X Y = snd _ _ :=
  (exists_fatJoinCylinderComparison X Y).choose_spec.1

@[reassoc]
theorem ι₀_fatJoinCylinderComparison (X Y : SSet.{u}) :
    SSet.ι₀ ≫ fatJoinCylinderComparison X Y = fst X Y ≫ simplicialJoinInl X Y :=
  (exists_fatJoinCylinderComparison X Y).choose_spec.2.1

@[reassoc]
theorem ι₁_fatJoinCylinderComparison (X Y : SSet.{u}) :
    SSet.ι₁ ≫ fatJoinCylinderComparison X Y = snd X Y ≫ simplicialJoinInr X Y :=
  (exists_fatJoinCylinderComparison X Y).choose_spec.2.2

variable (X Y : SSet.{u})

/-- **The comparison `X ⋄ Y ⟶ X ⋆ Y`** of HTT §4.2.1: the identity on `X` and on `Y`, and
`fatJoinCylinderComparison` on the cylinder. -/
def fatJoinComparison : fatJoin X Y ⟶ simplicialJoin X Y :=
  fatJoin.desc (simplicialJoinInl X Y) (fatJoinCylinderComparison X Y) (simplicialJoinInr X Y)
    (ι₀_fatJoinCylinderComparison X Y) (ι₁_fatJoinCylinderComparison X Y)

@[reassoc (attr := simp)]
theorem fatJoinInl_comparison : fatJoinInl X Y ≫ fatJoinComparison X Y = simplicialJoinInl X Y :=
  fatJoin.inl_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem fatJoinCylinder_comparison :
    fatJoinCylinder X Y ≫ fatJoinComparison X Y = fatJoinCylinderComparison X Y :=
  fatJoin.cylinder_desc _ _ _ _ _

@[reassoc (attr := simp)]
theorem fatJoinInr_comparison : fatJoinInr X Y ≫ fatJoinComparison X Y = simplicialJoinInr X Y :=
  fatJoin.inr_desc _ _ _ _ _

/-- The fat-join comparison preserves the specified interval coordinate. -/
@[reassoc]
theorem fatJoinComparison_color : fatJoinComparison X Y ≫ simplicialJoinColor X Y =
    fatJoinProjection X Y := by
  apply fatJoin.hom_ext
  · rw [fatJoinInl_comparison_assoc, fatJoinInl_projection, simplicialJoinInl_color,
      stdSimplex.δ_one_eq_const, SSet.comp_const]
  · rw [fatJoinCylinder_comparison_assoc, fatJoinCylinder_projection, fatJoinCylinderComparison_color]
  · rw [fatJoinInr_comparison_assoc, fatJoinInr_projection, simplicialJoinInr_color,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]

end Comparison

section Fibres

local notation "endpoint" => LeanFormalizations.Quasicategories.endpoint

variable (X Y : SSet.{u})

/-- The inclusion of `X` in `X ⋄ Y` is a monomorphism: followed by the comparison, it is the
inclusion of `X` in the join. -/
instance mono_fatJoinInl : Mono (fatJoinInl X Y) := by
  have : Mono (simplicialJoinInl X Y) := LeanFormalizations.Quasicategories.mono_inl X Y
  exact mono_of_mono_fac (fatJoinInl_comparison X Y)

/-- The inclusion of `Y` in `X ⋄ Y` is a monomorphism. -/
instance mono_fatJoinInr : Mono (fatJoinInr X Y) := by
  have : Mono (simplicialJoinInr X Y) := LeanFormalizations.Quasicategories.mono_inr X Y
  exact mono_of_mono_fac (fatJoinInr_comparison X Y)

variable {X Y}

/-- Every simplex of `X ⋄ Y` comes from `X`, from `Y` or from the cylinder. -/
private theorem simplex_cases {k : ℕ} (σ : Δ[k] ⟶ fatJoin X Y) :
    (∃ x, σ = x ≫ fatJoinInl X Y) ∨ (∃ y, σ = y ≫ fatJoinInr X Y) ∨
      ∃ c, σ = c ≫ fatJoinCylinder X Y := by
  let n : SimplexCategoryᵒᵖ := op ⦋k⦌
  have hu : IsPushout ((fatJoinUpperEnd X Y).app n) ((snd X Y).app n)
      ((pushout.inl (fatJoinUpperEnd X Y) (snd X Y)).app n)
      ((pushout.inr (fatJoinUpperEnd X Y) (snd X Y)).app n) :=
    (IsPushout.of_hasPushout (fatJoinUpperEnd X Y) (snd X Y)).map
      ((evaluation _ (Type u)).obj n)
  have hl : IsPushout ((SSet.ι₀ : X ⊗ Y ⟶ _).app n) ((fst X Y).app n)
      ((pushout.inl (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).app n)
      ((pushout.inr (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).app n) :=
    (IsPushout.of_hasPushout (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).map
      ((evaluation _ (Type u)).obj n)
  have key {A : SSet.{u}} (j : A ⟶ fatJoin X Y) (a : A.obj n)
      (h : j.app n a = SSet.yonedaEquiv σ) : σ = SSet.yonedaEquiv.symm a ≫ j :=
    SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h])
  obtain ⟨p, hp⟩ | ⟨y, hy⟩ := Types.eq_or_eq_of_isPushout hu (SSet.yonedaEquiv σ)
  · obtain ⟨c, rfl⟩ | ⟨x, rfl⟩ := Types.eq_or_eq_of_isPushout hl p
    · exact .inr (.inr ⟨_, key (fatJoinCylinder X Y) c hp⟩)
    · exact .inl ⟨_, key (fatJoinInl X Y) x hp⟩
  · exact .inr (.inl ⟨_, key (fatJoinInr X Y) y hy⟩)

/-- A simplex of `X ⋄ Y` over the vertex `0` of `Δ¹` comes from `X`. -/
private theorem exists_inl_of_simplex {k : ℕ} (σ : Δ[k] ⟶ fatJoin X Y)
    (hσ : σ ≫ fatJoinProjection X Y = endpoint Δ[k] 0) : ∃ x, σ = x ≫ fatJoinInl X Y := by
  obtain h | ⟨y, rfl⟩ | ⟨c, rfl⟩ := simplex_cases σ
  · exact h
  · rw [Category.assoc, fatJoinInr_projection, SSet.comp_const] at hσ
    exact (LeanFormalizations.Quasicategories.endpoints_ne k hσ.symm).elim
  · rw [Category.assoc, fatJoinCylinder_projection] at hσ
    refine ⟨c ≫ fst _ _ ≫ fst X Y, ?_⟩
    have hc : c = (c ≫ fst _ _) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
      · rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const, hσ]
    conv_lhs => rw [hc]
    simp only [Category.assoc, ι₀_fatJoinCylinder]

/-- A simplex of `X ⋄ Y` over the vertex `1` of `Δ¹` comes from `Y`. -/
private theorem exists_inr_of_simplex {k : ℕ} (σ : Δ[k] ⟶ fatJoin X Y)
    (hσ : σ ≫ fatJoinProjection X Y = endpoint Δ[k] 1) : ∃ y, σ = y ≫ fatJoinInr X Y := by
  obtain ⟨x, rfl⟩ | h | ⟨c, rfl⟩ := simplex_cases σ
  · rw [Category.assoc, fatJoinInl_projection, SSet.comp_const] at hσ
    exact (LeanFormalizations.Quasicategories.endpoints_ne k hσ).elim
  · exact h
  · rw [Category.assoc, fatJoinCylinder_projection] at hσ
    refine ⟨c ≫ fst _ _ ≫ snd X Y, ?_⟩
    have hc : c = (c ≫ fst _ _) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id]
      · rw [Category.assoc, SSet.ι₁_snd, SSet.comp_const, hσ]
    conv_lhs => rw [hc]
    simp only [Category.assoc, ι₁_fatJoinCylinder]

/-- A map into `X ⋄ Y` over the vertex `0` of `Δ¹` factors through `X`. -/
private theorem exists_inl {T : SSet.{u}} (a : T ⟶ fatJoin X Y)
    (ha : a ≫ fatJoinProjection X Y = endpoint T 0) : ∃ x, a = x ≫ fatJoinInl X Y :=
  LeanFormalizations.Quasicategories.factor_of_simplices a (fatJoinInl X Y) fun k σ ↦
    exists_inl_of_simplex (σ ≫ a) (by rw [Category.assoc, ha, SSet.comp_const])

/-- A map into `X ⋄ Y` over the vertex `1` of `Δ¹` factors through `Y`. -/
private theorem exists_inr {T : SSet.{u}} (a : T ⟶ fatJoin X Y)
    (ha : a ≫ fatJoinProjection X Y = endpoint T 1) : ∃ y, a = y ≫ fatJoinInr X Y :=
  LeanFormalizations.Quasicategories.factor_of_simplices a (fatJoinInr X Y) fun k σ ↦
    exists_inr_of_simplex (σ ≫ a) (by rw [Category.assoc, ha, SSet.comp_const])

variable (X Y)

/-- **The fibre of `p : X ⋄ Y ⟶ Δ¹` over `0` is `X`** (HTT p. 240): the square formed by
`fatJoinInl`, the projection and the vertex `0` of `Δ¹` is a pullback. -/
theorem isPullback_fatJoinInl_projection :
    IsPullback (fatJoinInl X Y) (SSet.stdSimplex.isTerminalObj₀.from X) (fatJoinProjection X Y)
      (SSet.stdSimplex.δ (1 : Fin 2)) := by
  refine LeanFormalizations.Quasicategories.isPullback_of_endpoint_factorization ?_ fun s ↦ ?_
  · rw [fatJoinInl_projection, SSet.stdSimplex.δ_one_eq_const, SSet.comp_const]
  · obtain ⟨a, ha⟩ := exists_inl s.fst (s.condition.trans
      ((congrArg (s.snd ≫ ·) SSet.stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)))
    exact ⟨a, ha.symm⟩

/-- **The fibre of `p : X ⋄ Y ⟶ Δ¹` over `1` is `Y`** (HTT p. 240): the square formed by
`fatJoinInr`, the projection and the vertex `1` of `Δ¹` is a pullback. -/
theorem isPullback_fatJoinInr_projection :
    IsPullback (fatJoinInr X Y) (SSet.stdSimplex.isTerminalObj₀.from Y) (fatJoinProjection X Y)
      (SSet.stdSimplex.δ (0 : Fin 2)) := by
  refine LeanFormalizations.Quasicategories.isPullback_of_endpoint_factorization ?_ fun s ↦ ?_
  · rw [fatJoinInr_projection, SSet.stdSimplex.δ_zero_eq_const, SSet.comp_const]
  · obtain ⟨a, ha⟩ := exists_inr s.fst (s.condition.trans
      ((congrArg (s.snd ≫ ·) SSet.stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)))
    exact ⟨a, ha.symm⟩

variable {X Y}

end Fibres

variable {X Y X' Y' : SSet.{u}}

/-- The three maps in the diagram of Cisinski 4.2.2 characterize the comparison. -/
theorem eq_fatJoinComparison {h : fatJoin X Y ⟶ simplicialJoin X Y}
    (hl : fatJoinInl X Y ≫ h = simplicialJoinInl X Y)
    (hr : fatJoinInr X Y ≫ h = simplicialJoinInr X Y)
    (hp : h ≫ simplicialJoinColor X Y = fatJoinProjection X Y) :
    h = fatJoinComparison X Y :=
  JoinEndpoint.hom_ext_of_endpointPullbacks _ _ _ (isPullback_fatJoinInl_projection X Y)
    (isPullback_fatJoinInr_projection X Y) hp (fatJoinComparison_color X Y)
    (hl.trans (fatJoinInl_comparison X Y).symm) (hr.trans (fatJoinInr_comparison X Y).symm)

/-- Cisinski 4.2.2, at the actual fat join and both of its summand inclusions. -/
theorem existsUnique_fatJoinComparison (X Y : SSet.{u}) :
    ∃! c : fatJoin X Y ⟶ simplicialJoin X Y,
      fatJoinInl X Y ≫ c = simplicialJoinInl X Y ∧
      fatJoinInr X Y ≫ c = simplicialJoinInr X Y ∧
      c ≫ simplicialJoinColor X Y = fatJoinProjection X Y :=
  ⟨fatJoinComparison X Y, ⟨fatJoinInl_comparison X Y, fatJoinInr_comparison X Y,
    fatJoinComparison_color X Y⟩, fun _ h ↦ eq_fatJoinComparison h.1 h.2.1 h.2.2⟩

@[reassoc]
theorem fatJoinProjection_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map f g ≫ fatJoinProjection X' Y' = fatJoinProjection X Y := by
  apply fatJoin.hom_ext
  · simp
  · simp
  · simp

/-- The same comparison commutes with maps in both factors. -/
@[reassoc]
theorem fatJoinComparison_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    fatJoin.map f g ≫ fatJoinComparison X' Y' =
      fatJoinComparison X Y ≫ simplicialJoinBifunctor.map (f ×ₘ g) := by
  apply JoinEndpoint.hom_ext_of_endpointPullbacks (fatJoinProjection X Y) _ _
    (isPullback_fatJoinInl_projection X Y) (isPullback_fatJoinInr_projection X Y)
  · rw [Category.assoc, fatJoinComparison_color, fatJoinProjection_naturality]
  · rw [Category.assoc, simplicialJoinColor_naturality, fatJoinComparison_color]
  · simp [simplicialJoinInl_naturality]
  · simp [simplicialJoinInr_naturality]

end
end LeanFormalizations.Quasicategories
