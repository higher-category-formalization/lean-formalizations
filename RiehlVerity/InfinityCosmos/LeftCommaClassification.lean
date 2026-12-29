module

public import RiehlVerity.InfinityCosmos.LeftLiftingCommaCriterion
public import RiehlVerity.InfinityCosmos.InternalConeRestriction
public import RiehlVerity.InfinityCosmos.DiagramLimits
import all RiehlVerity.InfinityCosmos.CommaClassification

/-!
# Left representations and colimits of families

[Riehl–Verity, Elements, p. 89, dual of Theorem 3.5.8](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=103)
and [Proposition 4.3.1, colimit clause, p. 109](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=123).

Restriction along a representative of the identity determines a cell
out of the left representation. The comparison now starts at the identity
test and is invertible on its source projection. Cancelling on this side
gives injectivity. The left factor formula computes evaluation after pasting.
This argument is dual to the right-hand proof in
[Shared #1181](https://github.com/higher-category-formalization/lean-formalizations/pull/1181)
and uses only the mounted comma and absolute lifting APIs.

Apply the result to the constant diagram map. The equivalence in the
enriched slice retains the original representing functor in both directions.

Mathlib (Apache-2.0, see LICENSES/Mathlib-Apache-2.0.txt):
[whiskering and exchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L79-L115)
by Yuma Mizuno (copyright 2021) and
[arrow equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L168)
by Markus Himmel (copyright 2020).
-/

public section

open CategoryTheory Bicategory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (ℓ : C ⟶ B)

local notation "S" => comma K ℓ (𝟙 B)
local notation "p₀" => ofHom (commaP0 K ℓ (𝟙 B))
local notation "p₁" => ofHom (commaP1 K ℓ (𝟙 B))
local notation "φ" => commaCell K ℓ (𝟙 B)
local notation "Cells" => (ofHom g ⟶ ofHom ℓ ≫ ofHom f)
local notation "Maps" => CommaMap K g f p₀ p₁
local notation "Classes" => Quotient (commaFiberedIsoSetoid K g f p₀ p₁)
local notation "I" => CommaMap K ℓ (𝟙 B) (𝟙 (of C)) (ofHom ℓ)

private theorem solve_target {L : Type*} [Bicategory L] {U V W : L}
    {a b : U ⟶ V} (p : V ⟶ W) {x y : U ⟶ W}
    (d : x ≅ a ≫ p ≫ 𝟙 W) (e : y ⟶ b ≫ p ≫ 𝟙 W) (t : x ⟶ y) :
    ∃ k : a ≫ p ⟶ b ≫ p,
      d.hom ≫ (α_ a p (𝟙 W)).inv ≫ (k ▷ 𝟙 W) ≫ (α_ b p (𝟙 W)).hom = t ≫ e := by
  let u := (α_ a p (𝟙 W)).hom ≫ d.inv ≫ t ≫ e ≫ (α_ b p (𝟙 W)).inv
  refine ⟨(ρ_ (a ≫ p)).inv ≫ u ≫ (ρ_ (b ≫ p)).hom, ?_⟩
  rw [whiskerRight_id]
  simp [u]

-- The comparison goes *from* the identity test and is invertible
-- after projection to the source of the represented arrow.
private theorem compare_tests (a b : of X ⟶ of S) (i : a ≫ p₀ ≅ b ≫ p₀)
    [IsIso (a ◁ φ)] : ∃ τ : a ⟶ b, τ ▷ p₀ = i.hom := by
  let t := (α_ a p₀ (ofHom ℓ)).inv ≫ (i.hom ▷ ofHom ℓ) ≫ (α_ b p₀ (ofHom ℓ)).hom
  let e := asIso (a ◁ φ)
  obtain ⟨k, hk⟩ := solve_target (a := a) (b := b) p₁ e (b ◁ φ) t
  obtain ⟨τ, ht, _⟩ := comma_twoCellInduction K ℓ (𝟙 B) i.hom k hk
  exact ⟨τ, ht⟩

private theorem detect {L : Type*} [Bicategory L] {U V W T : L} {a b : U ⟶ V}
    {p : V ⟶ W} {g : W ⟶ T} {l : V ⟶ T}
    (τ : a ⟶ b) (hi : IsIso (τ ▷ p)) {d e : p ≫ g ⟶ l}
    (h : a ◁ d = a ◁ e) : b ◁ d = b ◁ e := by
  have : IsIso (τ ▷ (p ≫ g)) := by
    rw [whiskerRight_comp]
    infer_instance
  apply (cancel_epi (τ ▷ (p ≫ g))).mp
  rw [← whisker_exchange, ← whisker_exchange, h]

private theorem restrict_injective (i : of C ⟶ of S) (hi : i ≫ p₀ = 𝟙 (of C))
    [IsIso (i ◁ φ)] {d e : p₀ ≫ ofHom g ⟶ p₁ ≫ ofHom f}
    (h : i ◁ d = i ◁ e) : d = e := by
  have ha : IsIso ((p₀ ≫ i) ◁ φ) := by
    rw [comp_whiskerLeft]
    infer_instance
  have w : (p₀ ≫ i) ≫ p₀ = 𝟙 (of S) ≫ p₀ := by
    rw [Bicategory.Strict.id_comp, Bicategory.Strict.assoc, hi, Bicategory.Strict.comp_id]
  obtain ⟨τ, ht⟩ := compare_tests K ℓ (p₀ ≫ i) (𝟙 (of S)) (eqToIso w)
  have ht' : IsIso (τ ▷ p₀) := by rw [ht]; infer_instance
  have he := detect (g := ofHom g) τ ht' (d := d) (e := e)
    (by rw [comp_whiskerLeft, comp_whiskerLeft, h])
  rw [id_whiskerLeft, id_whiskerLeft] at he
  exact (cancel_mono _).mp ((cancel_epi _).mp he)

private theorem restrict_eq (i : I) (y : Maps) :
    Arrow.mk (commaPastedCell K g f (𝟙 (of C)) (ofHom ℓ)
        (leftLiftingCommaMapComp K f g ℓ i y)) =
      Arrow.mk (i.hom ◁ commaPastedCell K g f p₀ p₁ y) := by
  rw [arrow_mk_commaPastedCell]
  change Arrow.mk ((i.hom ≫ y.hom) ◁ commaCell K g f) = _
  simp only [commaPastedCell, whiskerLeft_comp, whiskerLeft_eqToHom,
    comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  erw [whiskerLeft_eqToHom, Arrow.arrow_mk_comp_eqToHom]
  rfl

private theorem identity_factor {L : Type*} [Bicategory L] {A B C : L}
    {ℓ : C ⟶ B} {f : B ⟶ A} {g : C ⟶ A} (η : g ⟶ ℓ ≫ f) :
    (λ_ g).inv ≫ leftFactor (LeftLift.mk ℓ η) (𝟙 C) ℓ
      (((λ_ ℓ).hom ≫ (ρ_ ℓ).inv) ≫ (ρ_ ℓ).hom) = η := by
  simp only [leftFactor, LeftLift.whisker_unit]
  bicategory

local notation "IdCell" => Iso.hom (λ_ (ofHom ℓ)) ≫ Iso.inv (ρ_ (ofHom ℓ))

private def evaluate (i : I) (y : Maps) : Cells :=
  (λ_ (ofHom g)).inv ≫ commaPastedCell K g f (𝟙 (of C)) (ofHom ℓ)
    (leftLiftingCommaMapComp K f g ℓ i y)

private theorem evaluate_pasting (i : I)
    (hi : commaPastedCell K ℓ (𝟙 B) (𝟙 (of C)) (ofHom ℓ) i = IdCell) (η : Cells) :
    evaluate K f g ℓ i (leftLiftingCommaMap K f g ℓ η) = η := by
  rw [evaluate, leftLiftingCommaMapComp_pastedCell, hi]
  exact identity_factor η

private theorem evaluate_iff (i : I)
    (hi : commaPastedCell K ℓ (𝟙 B) (𝟙 (of C)) (ofHom ℓ) i = IdCell) (y z : Maps) :
    evaluate K f g ℓ i y = evaluate K f g ℓ i z ↔
      commaPastedCell K g f p₀ p₁ y = commaPastedCell K g f p₀ p₁ z := by
  rw [evaluate, evaluate, cancel_epi, ← Arrow.mk_inj, restrict_eq, restrict_eq, Arrow.mk_inj]
  refine ⟨?_, fun h ↦ by rw [h]⟩
  have his : IsIso (i.hom ◁ φ) := by
    have h := (arrow_mk_commaPastedCell K ℓ (𝟙 B) _ _ i).symm.trans (congrArg Arrow.mk hi)
    exact (Arrow.isIso_iff_isIso_of_isIso (eqToHom h)).mpr
      ((λ_ (ofHom ℓ)) ≪≫ (ρ_ (ofHom ℓ)).symm).isIso_hom
  exact restrict_injective K f g ℓ i.hom i.fac₀

private theorem identity_test :
    ∃ i : I, commaPastedCell K ℓ (𝟙 B) (𝟙 (of C)) (ofHom ℓ) i = IdCell := by
  obtain ⟨x, hx⟩ := (commaClassification K ℓ (𝟙 B) (𝟙 (of C)) (ofHom ℓ)).surjective
    (IdCell)
  exact ⟨x.out, by rw [← commaClassification_mk, Quotient.out_eq, hx]; rfl⟩

private theorem class_eq (y z : Maps) :
    (Quotient.mk (commaFiberedIsoSetoid K g f p₀ p₁) y = Quotient.mk _ z) ↔
      commaPastedCell K g f p₀ p₁ y = commaPastedCell K g f p₀ p₁ z :=
  by rw [← commaClassification_mk, ← commaClassification_mk, Equiv.apply_eq_iff_eq]

/-- The left dual of 3.5.8, stated on p.89. Pasting with the left
representation followed by induction gives every class exactly once. -/
def leftCommaClassification : Cells ≃ Classes := by
  refine Equiv.ofBijective (fun η ↦ Quotient.mk _ (leftLiftingCommaMap K f g ℓ η)) ?_
  obtain ⟨i, hi⟩ := identity_test K ℓ
  constructor
  · intro η θ h
    have he := (evaluate_iff K f g ℓ i hi _ _).mpr ((class_eq K f g ℓ _ _).mp h)
    rwa [evaluate_pasting K f g ℓ i hi, evaluate_pasting K f g ℓ i hi] at he
  · intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    refine ⟨evaluate K f g ℓ i y, (class_eq K f g ℓ _ _).mpr ?_⟩
    exact (evaluate_iff K f g ℓ i hi _ _).mp (evaluate_pasting K f g ℓ i hi _)

theorem leftCommaClassification_apply (η : Cells) :
    leftCommaClassification K f g ℓ η =
      Quotient.mk _ (leftLiftingCommaMap K f g ℓ η) := by rfl

/-- Restriction to any identity representative computes the inverse. -/
theorem leftCommaClassification_symm_mk (i : I)
    (hi : commaPastedCell K ℓ (𝟙 B) (𝟙 (of C)) (ofHom ℓ) i = IdCell) (y : Maps) :
    (leftCommaClassification K f g ℓ).symm (Quotient.mk _ y) =
      (λ_ (ofHom g)).inv ≫ commaPastedCell K g f (𝟙 (of C)) (ofHom ℓ)
        (leftLiftingCommaMapComp K f g ℓ i y) := by
  apply (leftCommaClassification K f g ℓ).injective
  rw [Equiv.apply_symm_apply, leftCommaClassification_apply]
  exact ((class_eq K f g ℓ _ _).mpr ((evaluate_iff K f g ℓ i hi _ _).mp
    (evaluate_pasting K f g ℓ i hi _))).symm

theorem leftCommaClassification_eq_mk_iff (η : Cells) (y : Maps) :
    leftCommaClassification K f g ℓ η = Quotient.mk _ y ↔
      commaPastedCell K g f p₀ p₁ y = leftLiftingCommaCell K f g ℓ η := by
  rw [leftCommaClassification_apply, class_eq, leftLiftingCommaMap_pastedCell, eq_comm]

/-- The absolute lifting test works for every representative of the class. -/
theorem isAbsKan_iff_leftCommaEquivalence (η : Cells) (y : Maps)
    (hy : leftCommaClassification K f g ℓ η = Quotient.mk _ y) :
    Nonempty (LeftLift.IsAbsKan (LeftLift.mk (ofHom ℓ) η)) ↔
      ∃ e : Bicategory.Equivalence (of (leftRepresentation K ℓ)) (of (commaSlice K g f)),
        e.hom = ofHom (leftLiftingCommaSliceHomOfRealization K f g ℓ y) :=
  leftLifting_isAbsKan_iff_commaSliceEquivalence_of_realization K f g ℓ η y
    ((leftCommaClassification_eq_mk_iff K f g ℓ η y).mp hy)

/-- The very same functor left represents the comma object exactly
when it admits an absolute left lifting cell. -/
theorem commaLeftRepresentedBy_iff_exists_isAbsKan :
    CommaLeftRepresentedBy K g f ℓ ↔
    ∃ η : Cells, Nonempty (LeftLift.IsAbsKan (LeftLift.mk (ofHom ℓ) η)) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  constructor
  · rintro ⟨e⟩
    let k : S ⟶ comma K g f := e.inv.left
    have w : k ≫ commaProjection K g f = commaProjection K ℓ (𝟙 B) := Slice.triangle e.inv
    rw [commaProjection_eq_prod_lift K g f, commaProjection_eq_prod_lift K ℓ (𝟙 B)] at w
    have h₀ : k ≫ commaP0 K g f = commaP0 K ℓ (𝟙 B) := by
      simpa only [Category.assoc, prod.lift_snd] using
        congrArg (fun h ↦ h ≫ (prod.snd (X := B) (Y := C))) w
    have h₁ : k ≫ commaP1 K g f = commaP1 K ℓ (𝟙 B) := by
      simpa only [Category.assoc, prod.lift_fst] using
        congrArg (fun h ↦ h ≫ (prod.fst (X := B) (Y := C))) w
    let y : Maps := ⟨ofHom k, h₀, h₁⟩
    obtain ⟨η, hη⟩ := (leftCommaClassification K f g ℓ).surjective (Quotient.mk _ y)
    exact ⟨η, (isAbsKan_iff_leftCommaEquivalence K f g ℓ η y hη).mpr
      ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm, rfl⟩⟩
  · rintro ⟨η, hη⟩
    obtain ⟨e, _⟩ := (leftLifting_isAbsKan_iff_commaSliceEquivalence K f g ℓ η).mp hη
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩

namespace DiagramLimits

variable (J : SSet.{v}) (A : D) (d : C ⟶ (K.cotensor J A).obj)

/-- Proposition 4.3.1, fixed colimit functor, simplicial shape. -/
theorem colimit_iff_leftRepresentedBy (c : C ⟶ A) :
    (∃ η, IsColimit K J A (ofHom d) (ofHom c) η) ↔
      CommaLeftRepresentedBy K d (K.cotensor J A).diagonal c :=
  (commaLeftRepresentedBy_iff_exists_isAbsKan K _ _ _).symm

/-- A family has a colimit iff its comma object of cocones is left representable. -/
theorem hasColimit_iff_leftRepresentable :
    HasColimit K J A (ofHom d) ↔ CommaLeftRepresentable K d (K.cotensor J A).diagonal :=
  exists_congr (colimit_iff_leftRepresentedBy K J A d)

end DiagramLimits

namespace InternalConeRestriction

open InternalDiagramRestriction

variable [HasBinaryProducts D] {K : InfinityCosmos D} (P : CartesianClosed K)
    {T : D} (hT : IsTerminal T) (J A : D) (d : C ⟶ diagrams P J A)

/-- Proposition 4.3.1, fixed colimit functor, internal shape. -/
theorem colimit_iff_leftRepresentedBy (c : C ⟶ A) :
    (∃ η, IsColimit P hT (J := J) (A := A) (d := ofHom d) (s := ofHom c) η) ↔
      CommaLeftRepresentedBy K d (constant P hT J A) c :=
  (commaLeftRepresentedBy_iff_exists_isAbsKan K _ _ _).symm

/-- The existence statement for an arbitrary internally indexed family. -/
theorem hasColimit_iff_leftRepresentable :
    (∃ (c : of C ⟶ of A) (η : ofHom d ⟶ c ≫ constant₂ P hT J A), IsColimit P hT η) ↔
      CommaLeftRepresentable K d (constant P hT J A) :=
  exists_congr (colimit_iff_leftRepresentedBy P hT J A d)

end InternalConeRestriction

end

end LeanFormalizations.InfinityCosmos
