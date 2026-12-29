module

public import RiehlVerity.InfinityCosmos.AdjunctionPreservesLimits
public import RiehlVerity.InfinityCosmos.InternalFullyFaithfulReflection
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.EqToHom

/-!
# Testing preservation by transposing each cone and cocone

Riehl–Verity, [*Elements*, Exercise 2.4.iii](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=76)
and [Theorem 2.4.2](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=72).
At a test parameter h and vertex k, transpose the factorization through
the image of the given cone. The result is precisely the factorization
through the original cone with vertex kf, up to the diagonal square.
Both vertical maps are bijections, so this proves existence and uniqueness
without Lemma 2.4.1. The dual calculation uses the unit. We import the
existing image cells from AdjunctionPreservesLimits, but use neither of
its preservation proofs.

For internal diagrams the comparison of constant diagrams is proved on
all simplices of the mapping object, then transported to native 2-cells.

Mathlib uses the Apache-2.0 license (see `LICENSES/Mathlib-Apache-2.0.txt`).
All rights reserved.

* [Adjunction transposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L89-L119)
  by Yuma Mizuno and Joël Riou (copyright (c) 2025 Yuma Mizuno).
* [Whiskering and interchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L116)
  and [strict coherence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
  by Yuma Mizuno (copyright (c) 2021, 2022).
* [Whiskering congruence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/EqToHom.lean#L110-L115)
  by Robin Carlier (copyright (c) 2025) and
  [hom transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L51)
  by Yury Kudryashov (copyright (c) 2019).
* [Simplicial hom actions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L235)
  by Joël Riou (copyright (c) 2024).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Bicategory SimplicialCategory

universe u v w

namespace LeanFormalizations.InfinityCosmos

noncomputable section

namespace AbsoluteLifting

variable {M : Type u} [Bicategory.{w, v} M] [Strict M]
    {A B X Y D T : M} {p : A ⟶ X} {q : B ⟶ Y}
    {f : B ⟶ A} {u : A ⟶ B} {F : Y ⟶ X} {U : X ⟶ Y}
    {d : D ⟶ X} {s : D ⟶ A}

/-- Transpose the actual factorization through the image cone. -/
theorem rightFactor_transpose (a : Bicategory.Adjunction f u) (b : Bicategory.Adjunction F U)
    (w : q ≫ F = f ≫ p)
    {e₀ : p ≫ U ≫ F = (u ≫ f) ≫ p} {e₁ : 𝟙 A ≫ p = p ≫ 𝟙 X}
    (c : p ◁ b.counit = eqToHom e₀ ≫ a.counit ▷ p ≫ eqToHom e₁)
    (ρ : s ≫ p ⟶ d) (e : (s ≫ u) ≫ q = (s ≫ p) ≫ U)
    (h : T ⟶ D) (k : T ⟶ B) (β : k ⟶ h ≫ s ≫ u) :
    b.homEquiv₂.symm
      (rightFactor (RightLift.mk (s ≫ u) (eqToHom e ≫ ρ ▷ U)) h k β ≫ (α_ h d U).inv) =
    eqToHom (squareImageBase w k).symm ≫ rightFactor (RightLift.mk s ρ) h (k ≫ f)
      (a.homEquiv₂.symm (β ≫ (α_ h s u).inv)) := by
  change b.homEquiv₂.symm
      ((β ▷ q ≫ (α_ h (s ≫ u) q).hom ≫ h ◁ (eqToHom e ≫ ρ ▷ U)) ≫ (α_ h d U).inv) =
    eqToHom (squareImageBase w k).symm ≫ (a.homEquiv₂.symm (β ≫ (α_ h s u).inv)) ▷ p ≫ (α_ h s p).hom ≫ h ◁ ρ
  rw [whiskerLeft_comp, whisker_assoc_symm h ρ U]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Bicategory.Adjunction.homEquiv₂_symm_apply,
    comp_whiskerRight, whiskerRight_comp_symm (h ◁ ρ), Iso.inv_hom_id_assoc]
  rw [← whisker_exchange_assoc (h ◁ ρ) b.counit, comp_whiskerLeft, comp_whiskerLeft, c]
  rw [whiskerRight_comp_symm_assoc β q F, whiskerRight_congr w β,
    whiskerRight_comp_symm_assoc β f p]
  simp only [whiskerLeft_comp, comp_whiskerLeft, comp_whiskerRight, whisker_assoc,
    whiskerRight_id,
    Strict.associator_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Transpose the actual factorization through the image cocone. -/
theorem leftFactor_transpose (a : Bicategory.Adjunction u f) (b : Bicategory.Adjunction U F)
    (w : q ≫ F = f ≫ p)
    {e₀ : p ≫ 𝟙 X = 𝟙 A ≫ p} {e₁ : (u ≫ f) ≫ p = p ≫ U ≫ F}
    (c : p ◁ b.unit = eqToHom e₀ ≫ a.unit ▷ p ≫ eqToHom e₁)
    (η : d ⟶ s ≫ p) (e : (s ≫ u) ≫ q = (s ≫ p) ≫ U)
    (h : T ⟶ D) (k : T ⟶ B) (β : h ≫ s ≫ u ⟶ k) :
    b.homEquiv₂
      ((α_ h d U).hom ≫ leftFactor (LeftLift.mk (s ≫ u) (η ▷ U ≫ eqToHom e.symm)) h k β) =
    leftFactor (LeftLift.mk s η) h (k ≫ f)
      (a.homEquiv₂ ((α_ h s u).hom ≫ β)) ≫ eqToHom (squareImageBase w k) := by
  change b.homEquiv₂
      ((α_ h d U).hom ≫ (h ◁ (η ▷ U ≫ eqToHom e.symm) ≫ (α_ h (s ≫ u) q).inv) ≫ β ▷ q) =
    ((h ◁ η ≫ (α_ h s p).inv) ≫ (a.homEquiv₂ ((α_ h s u).hom ≫ β)) ▷ p) ≫
      eqToHom (squareImageBase w k)
  rw [whiskerLeft_comp, whisker_assoc_symm h η U]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Bicategory.Adjunction.homEquiv₂_apply,
    comp_whiskerRight, whiskerRight_comp_symm (h ◁ η)]
  rw [whisker_exchange_assoc (h ◁ η) b.unit, comp_whiskerLeft, comp_whiskerLeft, c]
  rw [whiskerRight_comp_symm β q F, whiskerRight_congr w β,
    whiskerRight_comp_symm_assoc β f p]
  simp only [whiskerLeft_comp, comp_whiskerLeft, comp_whiskerRight, whisker_assoc,
    whiskerRight_id, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, eqToHom_whiskerRight, whiskerLeft_eqToHom, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]

private theorem bijective_of_square {P Q R S : Type*} (g : P → Q) (t : R → S)
    (i : P ≃ R) (j : Q ≃ S) (H : ∀ x, j (g x) = t (i x))
    (ht : Function.Bijective t) : Function.Bijective g := by
  apply (Function.Bijective.of_comp_iff' j.bijective g).mp
  rw [show ⇑j ∘ g = t ∘ i from funext H]
  exact ht.comp i.bijective

/-- The two adjunctions identify the factorization problems for each parameter. -/
theorem mapRightDirect (a : Bicategory.Adjunction f u) (b : Bicategory.Adjunction F U)
    (w : q ≫ F = f ≫ p)
    {e₀ : p ≫ U ≫ F = (u ≫ f) ≫ p} {e₁ : 𝟙 A ≫ p = p ≫ 𝟙 X}
    (c : p ◁ b.counit = eqToHom e₀ ≫ a.counit ▷ p ≫ eqToHom e₁)
    (ρ : s ≫ p ⟶ d) (e : (s ≫ u) ≫ q = (s ≫ p) ≫ U)
    (H : Nonempty (RightLift.IsAbsKan (RightLift.mk s ρ))) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (s ≫ u) (eqToHom e ≫ ρ ▷ U))) := by
  apply (isAbsKan_iff_bijective_rightFactor _).mpr
  intro T h k
  refine bijective_of_square _ (rightFactor (RightLift.mk s ρ) h (k ≫ f))
    ((Iso.homCongr (Iso.refl k) (α_ h s u).symm).trans a.homEquiv₂.symm)
    (((Iso.homCongr (Iso.refl (k ≫ q)) (α_ h d U).symm).trans b.homEquiv₂.symm).trans
      (Iso.homCongr (eqToIso (squareImageBase w k)).symm (Iso.refl _))) ?_
    ((isAbsKan_iff_bijective_rightFactor _).mp H T h (k ≫ f))
  intro β
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom, Iso.symm_hom,
    Iso.symm_inv, eqToIso.hom, Category.id_comp, Category.comp_id,
    rightFactor_transpose a b w c, eqToHom_trans_assoc, eqToHom_refl]

/-- The dual square identifies cocone factorizations, at every parameter. -/
theorem mapLeftDirect (a : Bicategory.Adjunction u f) (b : Bicategory.Adjunction U F)
    (w : q ≫ F = f ≫ p)
    {e₀ : p ≫ 𝟙 X = 𝟙 A ≫ p} {e₁ : (u ≫ f) ≫ p = p ≫ U ≫ F}
    (c : p ◁ b.unit = eqToHom e₀ ≫ a.unit ▷ p ≫ eqToHom e₁)
    (η : d ⟶ s ≫ p) (e : (s ≫ u) ≫ q = (s ≫ p) ≫ U)
    (H : Nonempty (LeftLift.IsAbsKan (LeftLift.mk s η))) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk (s ≫ u) (η ▷ U ≫ eqToHom e.symm))) := by
  apply (isAbsKan_iff_bijective_leftFactor _).mpr
  intro T h k
  refine bijective_of_square _ (leftFactor (LeftLift.mk s η) h (k ≫ f))
    ((Iso.homCongr (α_ h s u).symm (Iso.refl k)).trans a.homEquiv₂)
    (((Iso.homCongr (α_ h d U).symm (Iso.refl (k ≫ q))).trans b.homEquiv₂).trans
      (Iso.homCongr (Iso.refl _) (eqToIso (squareImageBase w k)).symm)) ?_
    ((isAbsKan_iff_bijective_leftFactor _).mp H T h (k ≫ f))
  intro β
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom, Iso.symm_hom,
    Iso.symm_inv, eqToIso.inv, Category.id_comp, Category.comp_id,
    leftFactor_transpose a b w c η e h k β, Category.assoc, eqToHom_trans, eqToHom_refl]

end AbsoluteLifting

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
    {A B : C} {D : HomotopyTwoCategory C}

namespace DiagramLimits

open SimplicialCotensor

variable {J : SSet.{v}} {f : of B ⟶ of A} {u : of A ⟶ of B}

/-- Direct verification of (2.4.3) for a simplicial shape. -/
theorem IsLimit.mapRightAdjointDirect {d : D ⟶ diagrams K J A} {s : D ⟶ of A}
    {ρ : s ≫ constant K J A ⟶ d} (H : IsLimit K J A d s ρ) (a : Bicategory.Adjunction f u) :
    IsLimit K J B (d ≫ (action (K.cotensor J)).map u) (s ≫ u) (mapCone K J u ρ) :=
  AbsoluteLifting.mapRightDirect a (adjunction (K.cotensor J) a)
    (diagonal_map (K.cotensor J) f) (diagonal_counit (K.cotensor J) a)
    ρ (imageBase K J u s) H

/-- Direct verification for a simplicially indexed colimit. -/
theorem IsColimit.mapLeftAdjointDirect {d : D ⟶ diagrams K J B} {s : D ⟶ of B}
    {η : d ⟶ s ≫ constant K J B} (H : IsColimit K J B d s η) (a : Bicategory.Adjunction f u) :
    IsColimit K J A (d ≫ (action (K.cotensor J)).map f) (s ≫ f) (mapCocone K J f η) :=
  AbsoluteLifting.mapLeftDirect a (adjunction (K.cotensor J) a)
    (diagonal_map (K.cotensor J) u) (diagonal_unit (K.cotensor J) a)
    η (imageBase K J f s) H

end DiagramLimits

namespace InternalDiagramRestriction

open InternalFullyFaithfulReflection SimplicialBinaryProduct

variable [HasBinaryProducts C] (S : CartesianClosed K) {T : C} (hT : IsTerminal T) (J : C)

private theorem constant_vertex (A : C) :
    eHomEquiv SSet.{v} (constant S hT J A) ≫ ((S.exponential J A).homIso A).hom =
      eHomEquiv SSet.{v} (prod.fst : A ⨯ J ⟶ A) := by
  have h := constant_evaluate S hT J A (𝟙 A)
  rw [Category.id_comp, Category.comp_id] at h
  apply (eHomEquiv SSet.{v}).symm.injective
  rw [Equiv.symm_apply_apply, ← h]
  change _ = (eHomEquiv SSet.{v}).symm
    (𝟙 _ ≫ eHomEquiv SSet.{v} (constant S hT J A) ≫ ((S.exponential J A).homIso A).hom)
  rw [Category.id_comp]

/-- Internal constants are natural on the whole simplicial mapping object. -/
theorem constant_power_enriched (A B : C) :
    (S.fixedExponent J).map A B ≫ eHomWhiskerRight SSet.{v} (constant S hT J A)
      (diagrams S J B) = eHomWhiskerLeft SSet.{v} A (constant S hT J B) := by
  apply (cancel_mono ((S.exponential J B).homIso A).hom).mp
  ext n a
  let i (X : C) := (eId SSet.{v} X).app n PUnit.unit
  let c (X : C) := (eHomEquiv SSet.{v} (constant S hT J X)).app n PUnit.unit
  let π (X : C) := (eHomEquiv SSet.{v} (prod.fst : X ⨯ J ⟶ X)).app n PUnit.unit
  have hc (X : C) : ((S.exponential J X).homIso X).hom.app n (c X) = π X :=
    congrArg (fun p ↦ p.app n PUnit.unit) (constant_vertex S hT J X)
  have hi (X Y : C) (b : (sHom X Y).obj n) :
      (sHomComp X X Y).app n (i X, b) = b :=
    congrArg (fun p ↦ p.app n b) (e_id_comp SSet.{v} X Y)
  have hm : (SimplicialBinaryProduct.mapHom K A J A J).app n (i A, i J) = i (A ⨯ J) :=
    congrArg (fun p ↦ p.app n PUnit.unit) (mapHom_id K A J)
  have hl := (S.exponential J A).uncurry_naturality_app (S.exponential J B) n
    (i A) (i J) (c A) a
  rw [SimplicialExponential.mapCurried, hi, SimplicialExponential.mapUncurried,
    hc, hm, hi] at hl
  have hr := congrArg (fun p ↦ p.app n (a, c B))
    ((S.exponential J B).homIso_naturality (Y := A) (X := B))
  change ((S.exponential J B).homIso A).hom.app n
      ((sHomComp A B (diagrams S J B)).app n (a, c B)) =
    (sHomComp (A ⨯ J) (B ⨯ J) B).app n
      ((SimplicialBinaryProduct.mapHom K A J B J).app n (a, i J),
        ((S.exponential J B).homIso B).hom.app n (c B)) at hr
  rw [hc] at hr
  have hf := congrArg (fun p ↦ p.app n (a, i J))
    (mapHom_fst K (A := A) (B := J) (A' := B) (B' := J))
  exact (hl.trans hf.symm).trans hr.symm


/-- Naturality for the native hom-categories, including all 2-cells. -/
theorem constant_power_functor (A B : C) :
    HomotopyTwoCategory.mapHom (S.fixedExponent J) A B ⋙
      precomp (of (diagrams S J B)) (constant₂ S hT J A) =
      postcomp (of A) (constant₂ S hT J B) := by
  let := K.functorSpaceQuasicategory ((S.fixedExponent J).obj A) (diagrams S J B)
  let := K.functorSpaceQuasicategory A B
  apply homFunctor_comp_injective A (diagrams S J B)
  change (HomotopyTwoCategory.mapHom (S.fixedExponent J) A B ⋙
      precomp (of (diagrams S J B)) (ofHom (constant S hT J A))) ⋙
      homFunctor A (diagrams S J B) =
    postcomp (of A) (ofHom (constant S hT J B)) ⋙ homFunctor A (diagrams S J B)
  erw [Functor.assoc, precomp_comp_homFunctor, ← Functor.assoc,
    mapHom_comp_homFunctor, postcomp_comp_homFunctor, postcomposition, Functor.assoc]
  have hh := congrArg (fun m ↦ SSet.hoFunctor.map m) (constant_power_enriched S hT J A B)
  erw [SSet.hoFunctor.map_comp] at hh
  exact congrArg (fun m ↦ homFunctor A B ⋙ m.toFunctor) hh

/-- The internal diagonal square for any specified 2-cell. -/
theorem constant_power_map₂ {l r : of A ⟶ of B} (α : l ⟶ r) :
    constant₂ S hT J A ◁ (mapEnriched (S.fixedExponent J)).map₂ α =
      eqToHom (constant_powerMap₂ S hT J l) ≫ α ▷ constant₂ S hT J B ≫
        eqToHom (constant_powerMap₂ S hT J r).symm :=
  Functor.congr_hom (constant_power_functor S hT J A B) α


private theorem combine_transports {N : Type*} [Category* N] {a b c d e f : N}
    (p : a = b) (q : b = c) (r : d = e) (s : e = f) (φ : c ⟶ d) :
    eqToHom p ≫ (eqToHom q ≫ φ ≫ eqToHom r) ≫ eqToHom s =
      eqToHom (p.trans q) ≫ φ ≫ eqToHom (r.trans s) := by
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

open InternalConeRestriction

variable {J} {f : B ⟶ A} {u : A ⟶ B}

/-- Internal instance of (2.4.3) for the actual fixed-exponent functor. -/
theorem isLimit_mapRightAdjoint {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    {ρ : s ≫ constant₂ S hT J A ⟶ d} (H : IsLimit S hT ρ)
    (a : Bicategory.Adjunction (ofHom f) (ofHom u)) :
    IsLimit S hT (mapCone S hT u ρ) := by
  let P := mapEnriched (S.fixedExponent J)
  refine AbsoluteLifting.mapRightDirect a (P.mapAdjunction a)
    (constant_powerMap₂ S hT J f)
    (e₀ := (congrArg (constant₂ S hT J A ≫ ·) (P.map_comp (ofHom u) (ofHom f)).symm).trans
      (constant_powerMap₂ S hT J (u ≫ f)))
    (e₁ := (constant_powerMap₂ S hT J (𝟙 A)).symm.trans
      (congrArg (constant₂ S hT J A ≫ ·) (P.map_id (of A))))
    ?_ ρ (imageBase S hT u s) H
  erw [P.mapAdjunction_counit' a, whiskerLeft_comp, whiskerLeft_comp]
  erw [constant_power_map₂ S hT J a.counit]
  erw [whiskerLeft_eqToHom, whiskerLeft_eqToHom]
  exact combine_transports _ _ _ _ _

/-- Internal colimits are preserved by the given left adjoint. -/
theorem isColimit_mapLeftAdjoint {d : D ⟶ of (diagrams S J B)} {s : D ⟶ of B}
    {η : d ⟶ s ≫ constant₂ S hT J B} (H : IsColimit S hT η)
    (a : Bicategory.Adjunction (ofHom f) (ofHom u)) :
    IsColimit S hT (mapCocone S hT f η) := by
  let P := mapEnriched (S.fixedExponent J)
  refine AbsoluteLifting.mapLeftDirect a (P.mapAdjunction a)
    (constant_powerMap₂ S hT J u)
    (e₀ := (congrArg (constant₂ S hT J B ≫ ·) (P.map_id (of B)).symm).trans
      (constant_powerMap₂ S hT J (𝟙 B)))
    (e₁ := (constant_powerMap₂ S hT J (f ≫ u)).symm.trans
      (congrArg (constant₂ S hT J B ≫ ·) (P.map_comp (ofHom f) (ofHom u))))
    ?_ η (imageBase S hT f s) H
  erw [P.mapAdjunction_unit' a, whiskerLeft_comp, whiskerLeft_comp]
  erw [constant_power_map₂ S hT J a.unit]
  erw [whiskerLeft_eqToHom, whiskerLeft_eqToHom]
  exact combine_transports _ _ _ _ _

end InternalDiagramRestriction

end

end LeanFormalizations.InfinityCosmos
