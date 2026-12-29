module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingAdjunction
public import RiehlVerity.InfinityCosmos.RightLiftingCommaCriterion

/-!
# Classifying maps from a right representation

[Riehl–Verity, *Elements of ∞-Category Theory*, Theorem 3.5.8,
pp.87–89](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=101).

Restriction to a test map with invertible comma cell detects equality
when its codomain leg is the identity. Indeed every test admits a
comparison to the normalized test, invertible on the codomain leg.
Naturality then determines the original cell. Restricting to a test
representing the identity gives the inverse of pasting, without a
prior choice of adjunction.

The identity specialization gives [Exercise 3.5.i](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=106)
and [Proposition 4.1.1 and Observation 4.1.2, pp.102–103](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=116).

Mathlib [whiskering and exchange](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L79-L115)
by Yuma Mizuno (copyright 2021),
[arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L168)
by Markus Himmel (copyright 2020). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Bicategory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (r : C ⟶ B)

local notation "R" => comma K (𝟙 B) r
local notation "p₀" => ofHom (commaP0 K (𝟙 B) r)
local notation "p₁" => ofHom (commaP1 K (𝟙 B) r)
local notation "φ" => commaCell K (𝟙 B) r
local notation "Cells" => (ofHom r ≫ ofHom f ⟶ ofHom g)
local notation "Maps" => CommaMap K f g p₀ p₁
local notation "Classes" => Quotient (commaFiberedIsoSetoid K f g p₀ p₁)

private theorem solve_square {L : Type*} [Bicategory L] {U V W : L}
    {a b : U ⟶ V} (p : V ⟶ W)
    {x y : U ⟶ W} (d : a ≫ p ≫ 𝟙 W ⟶ x) (e : b ≫ p ≫ 𝟙 W ≅ y) (t : x ⟶ y) :
    ∃ k : a ≫ p ⟶ b ≫ p,
      d ≫ t = ((α_ a p (𝟙 W)).inv ≫ (k ▷ 𝟙 W) ≫ (α_ b p (𝟙 W)).hom) ≫ e.hom := by
  let u := (α_ a p (𝟙 W)).hom ≫ d ≫ t ≫ e.inv ≫ (α_ b p (𝟙 W)).inv
  refine ⟨(ρ_ (a ≫ p)).inv ≫ u ≫ (ρ_ (b ≫ p)).hom, ?_⟩
  rw [whiskerRight_id]
  simp [u]

private theorem compare_tests (a b : of X ⟶ of R) (i : a ≫ p₁ ≅ b ≫ p₁)
    [IsIso (b ◁ φ)] : ∃ τ : a ⟶ b, τ ▷ p₁ = i.hom := by
  let t := (α_ a p₁ (ofHom r)).inv ≫ (i.hom ▷ ofHom r) ≫ (α_ b p₁ (ofHom r)).hom
  let e := asIso (b ◁ φ)
  obtain ⟨k, hk⟩ := solve_square (a := a) (b := b) p₀ (a ◁ φ) e t
  obtain ⟨τ, _, hτ⟩ := comma_twoCellInduction K (𝟙 B) r k i.hom hk
  exact ⟨τ, hτ⟩

private theorem detect {L : Type*} [Bicategory L] {U V W T : L} {a b : U ⟶ V}
    {p : V ⟶ W} {g : W ⟶ T} {l : V ⟶ T}
    (τ : a ⟶ b) (hi : IsIso (τ ▷ p)) {d e : l ⟶ p ≫ g}
    (h : b ◁ d = b ◁ e) : a ◁ d = a ◁ e := by
  have : IsIso (τ ▷ (p ≫ g)) := by
    rw [whiskerRight_comp]
    infer_instance
  apply (cancel_mono (τ ▷ (p ≫ g))).mp
  rw [whisker_exchange, whisker_exchange, h]

private theorem restrict_injective (i : of C ⟶ of R) (hi : i ≫ p₁ = 𝟙 (of C))
    [IsIso (i ◁ φ)] {d e : p₀ ≫ ofHom f ⟶ p₁ ≫ ofHom g}
    (h : i ◁ d = i ◁ e) : d = e := by
  have hb : IsIso ((p₁ ≫ i) ◁ φ) := by
    rw [comp_whiskerLeft]
    infer_instance
  have w : 𝟙 (of R) ≫ p₁ = (p₁ ≫ i) ≫ p₁ := by
    rw [Bicategory.Strict.id_comp, Bicategory.Strict.assoc, hi, Bicategory.Strict.comp_id]
  obtain ⟨τ, ht⟩ := compare_tests K r (𝟙 (of R)) (p₁ ≫ i) (eqToIso w)
  have ht' : IsIso (τ ▷ p₁) := by rw [ht]; infer_instance
  have he := detect (g := ofHom g) τ ht' (d := d) (e := e)
    (by rw [comp_whiskerLeft, comp_whiskerLeft, h])
  rw [id_whiskerLeft, id_whiskerLeft] at he
  exact (cancel_mono _).mp ((cancel_epi _).mp he)

local notation "I" => CommaMap K (𝟙 B) r (ofHom r) (𝟙 (of C))

private theorem paste_arrow {b : of X ⟶ of B} {c : of X ⟶ of C} (a : CommaMap K f g b c) :
    Arrow.mk (commaPastedCell K f g b c a) = Arrow.mk (a.hom ◁ commaCell K f g) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ commaCell K f g) _

private theorem restrict_eq (i : I) (y : Maps) :
    Arrow.mk (commaPastedCell K f g (ofHom r) (𝟙 (of C)) (rightLiftingCommaMapComp K f g r i y)) =
      Arrow.mk (i.hom ◁ commaPastedCell K f g p₀ p₁ y) := by
  rw [paste_arrow]
  change Arrow.mk ((i.hom ≫ y.hom) ◁ commaCell K f g) = _
  simp only [commaPastedCell, whiskerLeft_comp, whiskerLeft_eqToHom,
    comp_whiskerLeft, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  erw [whiskerLeft_eqToHom, Arrow.arrow_mk_comp_eqToHom]
  rfl

private theorem identity_factor {L : Type*} [Bicategory L] {A B C : L}
    {r : C ⟶ B} {f : B ⟶ A} {g : C ⟶ A} (ρ : r ≫ f ⟶ g) :
    rightFactor (RightLift.mk r ρ) (𝟙 C) r
      ((ρ_ r).inv ≫ (ρ_ r).hom ≫ (λ_ r).inv) ≫ (λ_ g).hom = ρ := by
  simp only [rightFactor, RightLift.whisker_counit]
  bicategory

private def evaluate (i : I) (y : Maps) : Cells :=
  commaPastedCell K f g (ofHom r) (𝟙 (of C)) (rightLiftingCommaMapComp K f g r i y) ≫
    (λ_ (ofHom g)).hom

private theorem evaluate_pasting (i : I)
    (hi : commaPastedCell K (𝟙 B) r (ofHom r) (𝟙 (of C)) i =
      (ρ_ (ofHom r)).hom ≫ (λ_ (ofHom r)).inv) (ρ : Cells) :
    evaluate K f g r i (rightLiftingCommaMap K f g r ρ) = ρ := by
  rw [evaluate, rightLiftingCommaMapComp_pastedCell, hi]
  exact identity_factor ρ

private theorem evaluate_iff (i : I)
    (hi : commaPastedCell K (𝟙 B) r (ofHom r) (𝟙 (of C)) i =
      (ρ_ (ofHom r)).hom ≫ (λ_ (ofHom r)).inv) (y z : Maps) :
    evaluate K f g r i y = evaluate K f g r i z ↔
      commaPastedCell K f g p₀ p₁ y = commaPastedCell K f g p₀ p₁ z := by
  rw [evaluate, evaluate, cancel_mono, ← Arrow.mk_inj, restrict_eq, restrict_eq, Arrow.mk_inj]
  refine ⟨?_, fun h ↦ by rw [h]⟩
  have his : IsIso (i.hom ◁ φ) := by
    have h := (paste_arrow K (𝟙 B) r i).symm.trans (congrArg Arrow.mk hi)
    exact (Arrow.isIso_iff_isIso_of_isIso (eqToHom h)).mpr
      ((ρ_ (ofHom r)) ≪≫ (λ_ (ofHom r)).symm).isIso_hom
  exact restrict_injective K f g r i.hom i.fac₁

private theorem identity_test :
    ∃ i : I, commaPastedCell K (𝟙 B) r (ofHom r) (𝟙 (of C)) i =
      (ρ_ (ofHom r)).hom ≫ (λ_ (ofHom r)).inv := by
  obtain ⟨x, hx⟩ := (commaClassification K (𝟙 B) r (ofHom r) (𝟙 (of C))).surjective
    ((ρ_ (ofHom r)).hom ≫ (λ_ (ofHom r)).inv)
  exact ⟨x.out, by rw [← commaClassification_mk, Quotient.out_eq, hx]; rfl⟩

private theorem class_eq (y z : Maps) :
    (Quotient.mk (commaFiberedIsoSetoid K f g p₀ p₁) y = Quotient.mk _ z) ↔
      commaPastedCell K f g p₀ p₁ y = commaPastedCell K f g p₀ p₁ z :=
  by rw [← commaClassification_mk, ← commaClassification_mk, Equiv.apply_eq_iff_eq]

/-- Theorem 3.5.8. Paste ρ with the right comma cone, then classify
the resulting cell by induction into the target comma object. -/
def rightCommaClassification : Cells ≃ Classes := by
  refine Equiv.ofBijective
    (fun ρ ↦ Quotient.mk _ (rightLiftingCommaMap K f g r ρ)) ?_
  obtain ⟨i, hi⟩ := identity_test K r
  constructor
  · intro ρ σ h
    have he := (evaluate_iff K f g r i hi _ _).mpr ((class_eq K f g r _ _).mp h)
    rwa [evaluate_pasting K f g r i hi, evaluate_pasting K f g r i hi] at he
  · intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    refine ⟨evaluate K f g r i y, (class_eq K f g r _ _).mpr ?_⟩
    exact (evaluate_iff K f g r i hi _ _).mp (evaluate_pasting K f g r i hi _)

theorem rightCommaClassification_apply (ρ : Cells) :
    rightCommaClassification K f g r ρ =
      Quotient.mk _ (rightLiftingCommaMap K f g r ρ) := by rfl

/-- Any realization of the identity gives the same inverse on all representatives. -/
theorem rightCommaClassification_symm_mk (i : I)
    (hi : commaPastedCell K (𝟙 B) r (ofHom r) (𝟙 (of C)) i =
      (ρ_ (ofHom r)).hom ≫ (λ_ (ofHom r)).inv) (y : Maps) :
    (rightCommaClassification K f g r).symm (Quotient.mk _ y) =
      commaPastedCell K f g (ofHom r) (𝟙 (of C)) (rightLiftingCommaMapComp K f g r i y) ≫
        (λ_ (ofHom g)).hom := by
  apply (rightCommaClassification K f g r).injective
  rw [Equiv.apply_symm_apply, rightCommaClassification_apply]
  exact ((class_eq K f g r _ _).mpr ((evaluate_iff K f g r i hi _ _).mp
    (evaluate_pasting K f g r i hi _))).symm

/-- Equality to a class is exactly realization of the prescribed pasting. -/
theorem rightCommaClassification_eq_mk_iff (ρ : Cells) (y : Maps) :
    rightCommaClassification K f g r ρ = Quotient.mk _ y ↔
      commaPastedCell K f g p₀ p₁ y = rightLiftingCommaCell K f g r ρ := by
  rw [rightCommaClassification_apply, class_eq, rightLiftingCommaMap_pastedCell, eq_comm]

/-- Any representative of the class works in the absolute lifting criterion. -/
theorem isAbsKan_iff_rightCommaEquivalence (ρ : Cells) (y : Maps)
    (hy : rightCommaClassification K f g r ρ = Quotient.mk _ y) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom r) ρ)) ↔
      ∃ e : Bicategory.Equivalence (of (rightRepresentation K r)) (of (commaSlice K f g)),
        e.hom = ofHom (rightLiftingCommaSliceHomOfRealization K f g r y) :=
  rightLifting_isAbsKan_iff_commaSliceEquivalence_of_realization K f g r ρ y
    ((rightCommaClassification_eq_mk_iff K f g r ρ y).mp hy)

/-- Representability by this very r is equivalent to the existence
of an absolute right lifting cell on r. -/
theorem commaRightRepresentedBy_iff_exists_isAbsKan :
    CommaRightRepresentedBy K f g r ↔
    ∃ ρ : Cells, Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom r) ρ)) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  constructor
  · rintro ⟨e⟩
    let k : R ⟶ comma K f g := e.inv.left
    have w : k ≫ commaProjection K f g = commaProjection K (𝟙 B) r := Slice.triangle e.inv
    rw [commaProjection_eq_prod_lift K f g, commaProjection_eq_prod_lift K (𝟙 B) r] at w
    have h₀ : k ≫ commaP0 K f g = commaP0 K (𝟙 B) r := by
      simpa only [Category.assoc, prod.lift_snd] using
        congrArg (fun h ↦ h ≫ (prod.snd (X := C) (Y := B))) w
    have h₁ : k ≫ commaP1 K f g = commaP1 K (𝟙 B) r := by
      simpa only [Category.assoc, prod.lift_fst] using
        congrArg (fun h ↦ h ≫ (prod.fst (X := C) (Y := B))) w
    let y : Maps := ⟨ofHom k, h₀, h₁⟩
    obtain ⟨ρ, hρ⟩ := (rightCommaClassification K f g r).surjective (Quotient.mk _ y)
    exact ⟨ρ, (isAbsKan_iff_rightCommaEquivalence K f g r ρ y hρ).mpr
      ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm, rfl⟩⟩
  · rintro ⟨ρ, hρ⟩
    obtain ⟨e, _⟩ := (rightLifting_isAbsKan_iff_commaSliceEquivalence K f g r ρ).mp hρ
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩

open AbsoluteLiftingAdjunction

variable (u : A ⟶ B)

/-- Exercise 3.5.i and Proposition 4.1.1, for the specified opposing functors. -/
theorem adjunction_iff_commaEquivalence :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom u)) ↔
      Nonempty (Bicategory.Equivalence (of (leftRepresentation K f))
        (of (rightRepresentation K u))) := by
  change _ ↔ CommaRightRepresentedBy K f (𝟙 A) u
  rw [commaRightRepresentedBy_iff_exists_isAbsKan]
  constructor
  · rintro ⟨a⟩
    exact ⟨a.counit, ⟨isAbsoluteRightKanLift a⟩⟩
  · rintro ⟨ε, ⟨hε⟩⟩
    exact ⟨adjunctionOfAbsoluteRightLift ε hε⟩

/-- The actual comparison induced by the specified counit is an equivalence. -/
theorem exists_transposingEquivalence (a : Bicategory.Adjunction (ofHom f) (ofHom u)) :
    ∃ e : Bicategory.Equivalence (of (rightRepresentation K u)) (of (leftRepresentation K f)),
      e.hom = ofHom (rightLiftingCommaSliceHom K f (𝟙 A) u a.counit) :=
  (rightLifting_isAbsKan_iff_commaSliceEquivalence K f (𝟙 A) u a.counit).mp
    ⟨isAbsoluteRightKanLift a⟩

/-- Observation 4.1.2. Composition with the transposing comparison
classifies the mate of χ, for every parameter and any map classifying χ. -/
theorem transposingEquivalence_pastedCell (a : Bicategory.Adjunction (ofHom f) (ofHom u))
    {b : of X ⟶ of B} {c : of X ⟶ of A} (χ : b ⟶ c ≫ ofHom u)
    (m : CommaMap K (𝟙 B) u b c)
    (hm : (ρ_ b).inv ≫ commaPastedCell K (𝟙 B) u b c m = χ) :
    commaPastedCell K f (𝟙 A) b c (rightLiftingCommaMapComp K f (𝟙 A) u m
      (rightLiftingCommaMap K f (𝟙 A) u a.counit)) ≫ (ρ_ c).hom =
      a.homEquiv₂.symm χ := by
  erw [rightLiftingCommaMapComp_pastedCell K f (𝟙 A) u a.counit m, hm]
  unfold rightFactor
  erw [← rightLiftEquiv_symm_apply a χ]
  change (𝟙 _ ≫ a.homEquiv₂.symm χ ≫ (ρ_ c).inv) ≫ (ρ_ c).hom = _
  simp

end

end LeanFormalizations.InfinityCosmos
