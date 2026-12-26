module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingIso

/-!
# Restriction of diagram families

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 2.4.5 and
Exercise 2.4.v with its dual. The chosen simplicial cotensors in an arbitrary
∞-cosmos give restriction on families, cones and cocones. Initiality tests
whether each cone is limiting, and finality tests whether each cocone is
colimiting, with arbitrary parameters in the homotopy 2-category.

The proofs use Mathlib's [whiskering and unitor laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L338-L393)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno) and the [coherence laws for
strict bicategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L42-L80)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno). The [terminality law for the
monoidal unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L81-L86)
comes from the file by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory CartesianMonoidalCategory

universe u v

namespace LeanFormalizations.InfinityCosmos.DiagramLimits

open HomotopyTwoCategory SimplicialCotensor

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) {I J L : SSet.{v}} (A : C) (k : I ⟶ J) (l : J ⟶ L)

/-- Restriction along a map of simplicial weights in the homotopy 2-category. -/
abbrev restriction : diagrams K J A ⟶ diagrams K I A :=
  ofHom ((K.cotensor J A).restrict (K.cotensor I A) k)

/-- The restriction square commutes with the two diagonals. -/
theorem constant_restriction : constant K I A = constant K J A ≫ restriction K A k := by
  exact (congrArg ((unit A).restrict (K.cotensor I A)) (comp_toUnit k).symm).trans
    ((K.cotensor I A).restrict_comp (K.cotensor J A) (unit A) k (toUnit J))

@[simp]
theorem restriction_id : restriction K A (𝟙 I) = 𝟙 (diagrams K I A) :=
  (K.cotensor I A).restrict_id

theorem restriction_comp : restriction K A (k ≫ l) =
    restriction K A l ≫ restriction K A k :=
  (K.cotensor I A).restrict_comp (K.cotensor J A) (K.cotensor L A) k l

variable {D : HomotopyTwoCategory C}

/-- The constant family on the summit is unchanged under restriction. -/
theorem restrictedBase (s : D ⟶ of A) :
    s ≫ constant K I A = (s ≫ constant K J A) ≫ restriction K A k :=
  (congrArg (s ≫ ·) (constant_restriction K A k)).trans
    (Strict.assoc s (constant K J A) (restriction K A k)).symm

/-- Identifies two successive restrictions of a family with restriction along the composite. -/
theorem restrictedFamily_comp (d : D ⟶ diagrams K L A) :
    (d ≫ restriction K A l) ≫ restriction K A k = d ≫ restriction K A (k ≫ l) :=
  (Strict.assoc d (restriction K A l) (restriction K A k)).trans
    (congrArg (d ≫ ·) (restriction_comp K A k l).symm)

/-- Identifies restriction along the identity with the given family. -/
theorem restrictedFamily_id (d : D ⟶ diagrams K I A) :
    d ≫ restriction K A (𝟙 I) = d :=
  (congrArg (d ≫ ·) (restriction_id (I := I) K A)).trans (Strict.comp_id d)

private theorem whiskerRight_transport {X Y Z : HomotopyTwoCategory C} {f g : X ⟶ Y}
    (α : f ⟶ g) {p q : Y ⟶ Z} (h : p = q) :
    α ▷ p = eqToHom (congrArg (f ≫ ·) h) ≫ α ▷ q ≫ eqToHom (congrArg (g ≫ ·) h.symm) := by
  cases h
  simp

variable {K A}

/-- Whisker a cone with restriction and identify the constant-family source. -/
def restrictCone {d : D ⟶ diagrams K J A} {s : D ⟶ of A}
    (ρ : s ≫ constant K J A ⟶ d) : s ≫ constant K I A ⟶ d ≫ restriction K A k :=
  eqToHom (restrictedBase K A k s) ≫ ρ ▷ restriction K A k

/-- Whisker a cocone with restriction and identify the constant-family target. -/
def restrictCocone {d : D ⟶ diagrams K J A} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant K J A) : d ≫ restriction K A k ⟶ s ≫ constant K I A :=
  η ▷ restriction K A k ≫ eqToHom (restrictedBase K A k s).symm

/-- Restriction of a cone along the identity transports its family endpoint. -/
theorem restrictCone_id {d : D ⟶ diagrams K I A} {s : D ⟶ of A}
    (ρ : s ≫ constant K I A ⟶ d) :
    restrictCone (𝟙 I) ρ = ρ ≫ eqToHom (restrictedFamily_id K A d).symm := by
  unfold restrictCone
  rw [whiskerRight_transport ρ (restriction_id K A)]
  conv_rhs => rw [whiskerRight_id_symm ρ]
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Restriction of a cocone along the identity transports its family endpoint. -/
theorem restrictCocone_id {d : D ⟶ diagrams K I A} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant K I A) :
    restrictCocone (𝟙 I) η = eqToHom (restrictedFamily_id K A d) ≫ η := by
  unfold restrictCocone
  rw [whiskerRight_transport η (restriction_id K A)]
  conv_rhs => rw [whiskerRight_id_symm η]
  simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Restriction along a composite is successive cone restriction followed by transport
of the family endpoint. -/
theorem restrictCone_comp {d : D ⟶ diagrams K L A} {s : D ⟶ of A}
    (ρ : s ≫ constant K L A ⟶ d) :
    restrictCone (k ≫ l) ρ =
      restrictCone k (restrictCone l ρ) ≫ eqToHom (restrictedFamily_comp K A k l d) := by
  unfold restrictCone
  rw [whiskerRight_transport ρ (restriction_comp K A k l), comp_whiskerRight,
    whiskerRight_comp_symm ρ]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

/-- Restriction along a composite is successive cocone restriction with transport
of the family endpoint. -/
theorem restrictCocone_comp {d : D ⟶ diagrams K L A} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant K L A) :
    restrictCocone (k ≫ l) η =
      eqToHom (restrictedFamily_comp K A k l d).symm ≫ restrictCocone k (restrictCocone l η) := by
  unfold restrictCocone
  rw [whiskerRight_transport η (restriction_comp K A k l), comp_whiskerRight,
    whiskerRight_comp_symm η]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

variable (K)

/-- Elements 2.4.5. A map is initial relative to K when restriction preserves
and reflects the limiting property of every specified cone. -/
def IsInitial : Prop :=
  ∀ (A : C) (D : HomotopyTwoCategory C) (d : D ⟶ diagrams K J A) (s : D ⟶ of A)
    (ρ : s ≫ constant K J A ⟶ d),
    IsLimit K J A d s ρ ↔ IsLimit K I A (d ≫ restriction K A k) s (restrictCone k ρ)

/-- Elements 2.4.5. A map is final relative to K when restriction preserves
and reflects the colimiting property of every specified cocone. -/
def IsFinal : Prop :=
  ∀ (A : C) (D : HomotopyTwoCategory C) (d : D ⟶ diagrams K J A) (s : D ⟶ of A)
    (η : d ⟶ s ≫ constant K J A),
    IsColimit K J A d s η ↔ IsColimit K I A (d ≫ restriction K A k) s (restrictCocone k η)

variable {K}

/-- The identity weight map is initial. -/
theorem isInitial_id (K : InfinityCosmos C) (I : SSet.{v}) : IsInitial K (𝟙 I) := by
  intro A D d s ρ
  rw [restrictCone_id]
  simpa only [Iso.refl_hom, id_whiskerRight, Category.id_comp, eqToIso.hom] using
    (isLimit_transport_iff (Iso.refl s) (eqToIso (restrictedFamily_id K A d).symm) ρ).symm

/-- The identity weight map is final. -/
theorem isFinal_id (K : InfinityCosmos C) (I : SSet.{v}) : IsFinal K (𝟙 I) := by
  intro A D d s η
  rw [restrictCocone_id]
  simpa only [Iso.refl_inv, id_whiskerRight, Category.comp_id, eqToIso.inv] using
    (isColimit_transport_iff (Iso.refl s) (eqToIso (restrictedFamily_id K A d).symm) η).symm

variable {k l}

/-- The limiting property agrees for composite and successive restriction. -/
theorem isLimit_restrictCone_comp_iff {d : D ⟶ diagrams K L A} {s : D ⟶ of A}
    (ρ : s ≫ constant K L A ⟶ d) :
    IsLimit K I A (d ≫ restriction K A (k ≫ l)) s (restrictCone (k ≫ l) ρ) ↔
      IsLimit K I A ((d ≫ restriction K A l) ≫ restriction K A k) s
        (restrictCone k (restrictCone l ρ)) := by
  rw [restrictCone_comp]
  simpa only [Iso.refl_hom, id_whiskerRight, Category.id_comp, eqToIso.hom] using
    isLimit_transport_iff (Iso.refl s) (eqToIso (restrictedFamily_comp K A k l d))
      (restrictCone k (restrictCone l ρ))

/-- The colimiting property agrees for composite and successive restriction. -/
theorem isColimit_restrictCocone_comp_iff {d : D ⟶ diagrams K L A} {s : D ⟶ of A}
    (η : d ⟶ s ≫ constant K L A) :
    IsColimit K I A (d ≫ restriction K A (k ≫ l)) s (restrictCocone (k ≫ l) η) ↔
      IsColimit K I A ((d ≫ restriction K A l) ≫ restriction K A k) s
        (restrictCocone k (restrictCocone l η)) := by
  rw [restrictCocone_comp]
  simpa only [Iso.refl_inv, id_whiskerRight, Category.comp_id, eqToIso.inv] using
    isColimit_transport_iff (Iso.refl s) (eqToIso (restrictedFamily_comp K A k l d))
      (restrictCocone k (restrictCocone l η))

/-- Initial weight maps compose. -/
theorem IsInitial.comp (hk : IsInitial K k) (hl : IsInitial K l) : IsInitial K (k ≫ l) :=
  fun A D d s ρ ↦ (hl A D d s ρ).trans <|
    (hk A D (d ≫ restriction K A l) s (restrictCone l ρ)).trans
      (isLimit_restrictCone_comp_iff ρ).symm

/-- Final weight maps compose. -/
theorem IsFinal.comp (hk : IsFinal K k) (hl : IsFinal K l) : IsFinal K (k ≫ l) :=
  fun A D d s η ↦ (hl A D d s η).trans <|
    (hk A D (d ≫ restriction K A l) s (restrictCocone l η)).trans
      (isColimit_restrictCocone_comp_iff η).symm

/-- The dual of Exercise 2.4.v. If the first map and the composite are initial,
then the second map is initial. -/
theorem IsInitial.of_comp (hk : IsInitial K k) (hkl : IsInitial K (k ≫ l)) : IsInitial K l :=
  fun A D d s ρ ↦ (hkl A D d s ρ).trans <|
    (isLimit_restrictCone_comp_iff ρ).trans
      (hk A D (d ≫ restriction K A l) s (restrictCone l ρ)).symm

/-- Exercise 2.4.v. If the first map and the composite are final,
then the second map is final. -/
theorem IsFinal.of_comp (hk : IsFinal K k) (hkl : IsFinal K (k ≫ l)) : IsFinal K l :=
  fun A D d s η ↦ (hkl A D d s η).trans <|
    (isColimit_restrictCocone_comp_iff η).trans
      (hk A D (d ≫ restriction K A l) s (restrictCocone l η)).symm

end

end LeanFormalizations.InfinityCosmos.DiagramLimits
