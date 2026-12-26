module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingIso
public import RiehlVerity.InfinityCosmos.InternalDiagramRestriction
import Mathlib.CategoryTheory.Bicategory.EqToHom

/-!
# Restriction of internally indexed cones and cocones

Riehl–Verity, *Elements of ∞-Category Theory*,
[Definition 2.4.5](https://math.jhu.edu/~eriehl/elements.pdf#page=74) and
[Exercise 2.4.v](https://math.jhu.edu/~eriehl/elements.pdf#page=76) with its dual.
In a cartesian closed ∞-cosmos, initiality and finality test the absolute
lifting property of each specified cone or cocone on an internally indexed
family. The parameter is any object of the homotopy 2-category.

The proofs adapt the transport and cancellation arguments in
[DiagramRestriction.lean](https://github.com/higher-category-formalization/lean-formalizations/blob/5cf08c04141599f3dd1aab7fdf744d9151364d5c/LeanFormalizations/InfinityCosmos/DiagramRestriction.lean)
to the constant-diagram square for internal powers.

We use Mathlib's [whiskering and unitor laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L338-L393)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strict bicategory coherence laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L42-L80)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno),
[whiskering congruence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/EqToHom.lean#L110-L115)
by Robin Carlier (copyright (c) 2025 Robin Carlier), and
[right and left Kan lifting interfaces](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L144-L329)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Bicategory

universe u v

namespace LeanFormalizations.InfinityCosmos.InternalConeRestriction

open HomotopyTwoCategory InternalDiagramRestriction AbsoluteLifting

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
    {K : InfinityCosmos C} (S : CartesianClosed K) {I J L T T' : C} (hT : IsTerminal T)
    {A : C} {D : HomotopyTwoCategory C} (k : I ⟶ J) (l : J ⟶ L)

/-- The constant diagram agrees for any two choices of terminal object. -/
theorem constant_eq (hT' : IsTerminal T') (J A : C) :
    constant S hT J A = constant S hT' J A := by
  apply ((S.exponential J A).homEquiv A).injective
  simpa only [Category.id_comp] using
    (constant_evaluate S hT J A (𝟙 A)).trans (constant_evaluate S hT' J A (𝟙 A)).symm

/-- Identifies restriction along the identity with the original family. -/
theorem restrictedFamily_id (A : C) (d : D ⟶ of (diagrams S I A)) :
    d ≫ restriction₂ S A (𝟙 I) = d :=
  (congrArg (fun r ↦ d ≫ ofHom r) (restriction_id S (I := I) A)).trans (Strict.comp_id d)

/-- Identifies two successive restrictions of a family with restriction along the composite. -/
theorem restrictedFamily_comp (A : C) (k : I ⟶ J) (l : J ⟶ L) (d : D ⟶ of (diagrams S L A)) :
    (d ≫ restriction₂ S A l) ≫ restriction₂ S A k = d ≫ restriction₂ S A (k ≫ l) :=
  (Strict.assoc d (restriction₂ S A l) (restriction₂ S A k)).trans
    (congrArg (fun r ↦ d ≫ ofHom r) (restriction_comp S A k l).symm)

/-- Right-whisker a cone with the internal restriction and identify the constant-family source. -/
def restrictCone {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (ρ : s ≫ constant₂ S hT J A ⟶ d) : s ≫ constant₂ S hT I A ⟶ d ≫ restriction₂ S A k :=
  eqToHom (restrictedBase₂ S hT A k s) ≫ ρ ▷ restriction₂ S A k

/-- Right-whisker a cocone with the internal restriction and identify the constant-family target. -/
def restrictCocone {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant₂ S hT J A) : d ≫ restriction₂ S A k ⟶ s ≫ constant₂ S hT I A :=
  η ▷ restriction₂ S A k ≫ eqToHom (restrictedBase₂ S hT A k s).symm

/-- Restriction of a cone along the identity transports its family endpoint. -/
theorem restrictCone_id {d : D ⟶ of (diagrams S I A)} {s : D ⟶ of A}
    (ρ : s ≫ constant₂ S hT I A ⟶ d) :
    restrictCone S hT (𝟙 I) ρ = ρ ≫ eqToHom (restrictedFamily_id S A d).symm := by
  unfold restrictCone
  rw [whiskerRight_congr (show restriction₂ S A (𝟙 I) = 𝟙 _ from restriction_id S A) ρ]
  conv_rhs => rw [whiskerRight_id_symm ρ]
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Restriction of a cocone along the identity transports its family endpoint. -/
theorem restrictCocone_id {d : D ⟶ of (diagrams S I A)} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant₂ S hT I A) :
    restrictCocone S hT (𝟙 I) η = eqToHom (restrictedFamily_id S A d) ≫ η := by
  unfold restrictCocone
  rw [whiskerRight_congr (show restriction₂ S A (𝟙 I) = 𝟙 _ from restriction_id S A) η]
  conv_rhs => rw [whiskerRight_id_symm η]
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Restriction along a composite is successive cone restriction followed by family transport. -/
theorem restrictCone_comp {d : D ⟶ of (diagrams S L A)} {s : D ⟶ of A}
    (ρ : s ≫ constant₂ S hT L A ⟶ d) :
    restrictCone S hT (k ≫ l) ρ =
      restrictCone S hT k (restrictCone S hT l ρ) ≫ eqToHom (restrictedFamily_comp S A k l d) := by
  unfold restrictCone
  rw [whiskerRight_congr (show restriction₂ S A (k ≫ l) =
      restriction₂ S A l ≫ restriction₂ S A k from restriction_comp S A k l) ρ,
    comp_whiskerRight, whiskerRight_comp_symm ρ]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Restriction along a composite is successive cocone restriction with family transport. -/
theorem restrictCocone_comp {d : D ⟶ of (diagrams S L A)} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant₂ S hT L A) :
    restrictCocone S hT (k ≫ l) η =
      eqToHom (restrictedFamily_comp S A k l d).symm ≫
        restrictCocone S hT k (restrictCocone S hT l η) := by
  unfold restrictCocone
  rw [whiskerRight_congr (show restriction₂ S A (k ≫ l) =
      restriction₂ S A l ≫ restriction₂ S A k from restriction_comp S A k l) η,
    comp_whiskerRight, whiskerRight_comp_symm η]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- The specified cone exhibits the summit as an absolute right lifting through the diagonal. -/
abbrev IsLimit {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (ρ : s ≫ constant₂ S hT J A ⟶ d) : Prop :=
  Nonempty (RightLift.IsAbsKan (RightLift.mk s ρ))

/-- The specified cocone exhibits the summit as an absolute left lifting through the diagonal. -/
abbrev IsColimit {d : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant₂ S hT J A) : Prop :=
  Nonempty (LeftLift.IsAbsKan (LeftLift.mk s η))

/-- Elements 2.4.5. An internal index functor is initial when restriction preserves and
reflects the limiting property of every specified cone. -/
def IsInitial : Prop :=
  ∀ (A : C) (D : HomotopyTwoCategory C) (d : D ⟶ of (diagrams S J A)) (s : D ⟶ of A)
    (ρ : s ≫ constant₂ S hT J A ⟶ d),
    IsLimit S hT ρ ↔ IsLimit S hT (restrictCone S hT k ρ)

/-- Elements 2.4.5. An internal index functor is final when restriction preserves and
reflects the colimiting property of every specified cocone. -/
def IsFinal : Prop :=
  ∀ (A : C) (D : HomotopyTwoCategory C) (d : D ⟶ of (diagrams S J A)) (s : D ⟶ of A)
    (η : d ⟶ s ≫ constant₂ S hT J A),
    IsColimit S hT η ↔ IsColimit S hT (restrictCocone S hT k η)

private theorem isLimit_family_iso {d d' : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (ψ : d ≅ d') (ρ : s ≫ constant₂ S hT J A ⟶ d) :
    IsLimit S hT (ρ ≫ ψ.hom) ↔ IsLimit S hT ρ := by
  simpa only [IsLimit, transportRight, Iso.refl_hom, id_whiskerRight, whiskerLeft_id,
    Category.id_comp] using
    isAbsKan_transportRight_iff (Iso.refl s) (Iso.refl (constant₂ S hT J A)) ψ ρ

private theorem isColimit_family_iso {d d' : D ⟶ of (diagrams S J A)} {s : D ⟶ of A}
    (ψ : d ≅ d') (η : d ⟶ s ≫ constant₂ S hT J A) :
    IsColimit S hT (ψ.inv ≫ η) ↔ IsColimit S hT η := by
  simpa only [IsColimit, transportLeft, Iso.refl_inv, id_whiskerRight, whiskerLeft_id,
    Category.comp_id] using
    isAbsKan_transportLeft_iff (Iso.refl s) (Iso.refl (constant₂ S hT J A)) ψ η

/-- The identity index functor is initial. -/
theorem isInitial_id (I : C) : IsInitial S hT (𝟙 I) := by
  intro A D d s ρ
  rw [restrictCone_id]
  exact (isLimit_family_iso S hT (eqToIso (restrictedFamily_id S A d).symm) ρ).symm

/-- The identity index functor is final. -/
theorem isFinal_id (I : C) : IsFinal S hT (𝟙 I) := by
  intro A D d s η
  rw [restrictCocone_id]
  exact (isColimit_family_iso S hT (eqToIso (restrictedFamily_id S A d).symm) η).symm

variable {S hT k l}

/-- The limiting property agrees for composite and successive restriction. -/
theorem isLimit_restrictCone_comp_iff {d : D ⟶ of (diagrams S L A)} {s : D ⟶ of A}
    (ρ : s ≫ constant₂ S hT L A ⟶ d) :
    IsLimit S hT (restrictCone S hT (k ≫ l) ρ) ↔
      IsLimit S hT (restrictCone S hT k (restrictCone S hT l ρ)) := by
  rw [restrictCone_comp]
  exact isLimit_family_iso S hT (eqToIso (restrictedFamily_comp S A k l d))
    (restrictCone S hT k (restrictCone S hT l ρ))

/-- The colimiting property agrees for composite and successive restriction. -/
theorem isColimit_restrictCocone_comp_iff {d : D ⟶ of (diagrams S L A)} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant₂ S hT L A) :
    IsColimit S hT (restrictCocone S hT (k ≫ l) η) ↔
      IsColimit S hT (restrictCocone S hT k (restrictCocone S hT l η)) := by
  rw [restrictCocone_comp]
  exact isColimit_family_iso S hT (eqToIso (restrictedFamily_comp S A k l d))
    (restrictCocone S hT k (restrictCocone S hT l η))

/-- Initial index functors compose. -/
theorem IsInitial.comp (hk : IsInitial S hT k) (hl : IsInitial S hT l) :
    IsInitial S hT (k ≫ l) :=
  fun A D d s ρ ↦ (hl A D d s ρ).trans <|
    (hk A D (d ≫ restriction₂ S A l) s (restrictCone S hT l ρ)).trans
      (isLimit_restrictCone_comp_iff ρ).symm

/-- Final index functors compose. -/
theorem IsFinal.comp (hk : IsFinal S hT k) (hl : IsFinal S hT l) :
    IsFinal S hT (k ≫ l) :=
  fun A D d s η ↦ (hl A D d s η).trans <|
    (hk A D (d ≫ restriction₂ S A l) s (restrictCocone S hT l η)).trans
      (isColimit_restrictCocone_comp_iff η).symm

/-- The dual of Exercise 2.4.v. Initiality of the first functor and composite implies
initiality of the second functor. -/
theorem IsInitial.of_comp (hk : IsInitial S hT k) (hkl : IsInitial S hT (k ≫ l)) :
    IsInitial S hT l :=
  fun A D d s ρ ↦ (hkl A D d s ρ).trans <|
    (isLimit_restrictCone_comp_iff ρ).trans
      (hk A D (d ≫ restriction₂ S A l) s (restrictCone S hT l ρ)).symm

/-- Exercise 2.4.v. Finality of the first functor and composite implies finality
of the second functor. -/
theorem IsFinal.of_comp (hk : IsFinal S hT k) (hkl : IsFinal S hT (k ≫ l)) :
    IsFinal S hT l :=
  fun A D d s η ↦ (hkl A D d s η).trans <|
    (isColimit_restrictCocone_comp_iff η).trans
      (hk A D (d ≫ restriction₂ S A l) s (restrictCocone S hT l η)).symm

end

end LeanFormalizations.InfinityCosmos.InternalConeRestriction
