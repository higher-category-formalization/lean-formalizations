module

public import RiehlVerity.InfinityCosmos.RepresentationMaps
public import RiehlVerity.InfinityCosmos.BrownFactorization
public import RiehlVerity.InfinityCosmos.SlicedCosmos
import RiehlVerity.InfinityCosmos.ChangeAdjointArrows
import all RiehlVerity.InfinityCosmos.CommaFiberedTransport
import all RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty

/-!
# A span for postcomposition by a family of arrows

[Riehl–Verity, *Elements*, Lemma 4.3.9, pp.112–113](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=126).
We use the direction b ⇒ a of the diagram and proof. We give an alternative
construction of the existential span. Choose any representative of pasting
with the given family, and take its Brown factorization in the sliced cosmos.
The apex parametrizes coherent isomorphisms out of the chosen representative.
We do not identify it with the triangle object in the printed proof.

Mathlib [fully faithful functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L111-L120)
by Kim Morrison (copyright 2018),
[adjointification](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L275-L281)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
[pullback lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L105-L127)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
[Quotient representatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Quot.lean#L359-L380)
by Johannes Hölzl (copyright 2017),
[whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean)
and [strictness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean)
by Yuma Mizuno (copyright 2021 and 2022),
[isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L400-L406)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn (copyright 2017 Kim Morrison).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet
open scoped Simplicial Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.PostcompositionSpan

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {X A : C}

section Brown

variable (m g : X ⟶ A)

/-- The image of the sections of a Brown retraction is precisely one
isomorphism class. The equations for both projections are strict. -/
theorem sections :
    (∃ s : X ⟶ K.brownObject m, s ≫ K.brownRetraction m = 𝟙 X ∧
      s ≫ K.brownProjection m = g) ↔ Nonempty (ofHom m ≅ ofHom g) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    let F := Bicategory.postcomp (of X) (ofHom (K.brownRetraction m))
    let : F.IsEquivalence := isEquivalence_postcomp K (K.trivialFibration_brownRetraction m).2 X
    let i : ofHom (K.brownSection m) ≅ ofHom s :=
      F.preimageIso (eqToIso (congrArg ofHom ((K.brownSection_retraction m).trans hs.symm)))
    exact ⟨eqToIso (congrArg ofHom (K.brownSection_projection m).symm) ≪≫
      Bicategory.whiskerRightIso i (ofHom (K.brownProjection m))⟩
  · rintro ⟨i⟩
    let := K.functorSpaceQuasicategory X A
    obtain ⟨a, h₀, h₁, _⟩ := Quasicategories.exists_coherentIso_representing_iso
      (x := homEquiv' X A m) (y := homEquiv' X A g) ((homFunctor X A).mapIso i)
    let T := K.cotensor coherentIso.{v} A
    let k := (T.homEquiv X).symm a
    have hk : T.homEquiv X k = a := Equiv.apply_symm_apply _ _
    have u : k ≫ K.coherentSourceEvaluation A = m := by
      apply (homEquiv' X A).injective
      rw [← K.coherentSourceEvaluation_homEquiv, hk]
      exact h₀
    have v : k ≫ K.coherentTargetEvaluation A = g := by
      apply (homEquiv' X A).injective
      rw [← K.coherentTargetEvaluation_homEquiv, hk]
      exact h₁
    have sq := K.brownRetraction_isPullback m
    have w := u.trans (Category.id_comp m).symm
    refine ⟨sq.lift k (𝟙 X) w, sq.lift_snd _ _ _, ?_⟩
    rw [K.brownProjection_eq, ← Category.assoc, sq.lift_fst, v]

end Brown

include K in
private theorem equivalence (m : X ⟶ A) :
    (∃ e : Bicategory.Equivalence (of X) (of A), e.hom = ofHom m) ↔
      IsRepresentableEquivalence m := by
  rw [isRepresentableEquivalence_iff_exists_inverse K m]
  constructor
  · rintro ⟨e, he⟩
    rw [← he]
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩

variable (b a : X ⟶ A) (α : ofHom b ⟶ ofHom a)

local notation "Rb" => rightRepresentation K b
local notation "Ra" => rightRepresentation K a
local notation "D" => Slice.sliced K (X ⨯ A)
local notation "q₀" => ofHom (commaP0 K (𝟙 A) b)
local notation "q₁" => ofHom (commaP1 K (𝟙 A) b)
local notation "Maps" => CommaMap K (𝟙 A) a q₀ q₁
local notation "M" r:max => rightLiftingCommaSliceHomOfRealization K (𝟙 A) a b r

/-- Construct the span for any representative of postcomposition. Its
right leg is a trivial fibration exactly when the given cell is invertible. -/
theorem span (r : Maps) (hr : RepresentationMaps.right K b a α = Quotient.mk _ r) :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    ∃ (P : K.Slice (X ⨯ A)) (p₀₁ : P ⟶ Rb) (p₀₂ : P ⟶ Ra),
      (K.isofibrations p₀₁.left ∧ IsRepresentableEquivalence p₀₁.left) ∧
      K.isofibrations p₀₂.left ∧
      (∀ g : Rb ⟶ Ra, (∃ s : Rb ⟶ P, s ≫ p₀₁ = 𝟙 _ ∧ s ≫ p₀₂ = g) ↔
        Nonempty (ofHom (M r) ≅ ofHom g)) ∧
      (IsIso α ↔ K.isofibrations p₀₂.left ∧ IsRepresentableEquivalence p₀₂.left) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  have ht := (D).trivialFibration_brownRetraction (M r)
  refine ⟨(D).brownObject (M r), (D).brownRetraction (M r), (D).brownProjection (M r),
    ⟨ht.1, (Slice.equivalence_iff _).mp ht.2⟩, (D).isofibration_brownProjection _,
    sections D (M r), ?_⟩
  exact (RepresentationMaps.isIso_iff_right K b a α r hr).trans <|
    (equivalence D (M r)).trans <|
      ((D).representableEquivalence_iff_trivialFibration_brownProjection (M r)).trans <|
        and_congr Iff.rfl (Slice.equivalence_iff _)

/-- Lemma 4.3.9 for the given family f. The representative is identified
by the displayed pasting and the section equations hold strictly. -/
theorem family (f : X ⟶ (K.cotensor Δ[1] A).obj) :
    let b := f ≫ (K.cotensor Δ[1] A).intervalEndpoint 0
    let a := f ≫ (K.cotensor Δ[1] A).intervalEndpoint 1
    let α : ofHom b ⟶ ofHom a := ofHom f ◁ K.genericArrow A
    let q := ofHom (commaP0 K (𝟙 A) b)
    let p := ofHom (commaP1 K (𝟙 A) b)
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    ∃ (r : CommaMap K (𝟙 A) a q p) (P : K.Slice (X ⨯ A))
      (l : P ⟶ rightRepresentation K b) (t : P ⟶ rightRepresentation K a),
      commaPastedCell K (𝟙 A) a q p r = commaCell K (𝟙 A) b ≫ p ◁ α ∧
      (K.isofibrations l.left ∧ IsRepresentableEquivalence l.left) ∧
      K.isofibrations t.left ∧
      (∀ g : rightRepresentation K b ⟶ rightRepresentation K a,
        (∃ s : rightRepresentation K b ⟶ P, s ≫ l = 𝟙 _ ∧ s ≫ t = g) ↔
        Nonempty (ofHom (rightLiftingCommaSliceHomOfRealization K (𝟙 A) a b r) ≅ ofHom g)) ∧
      (IsIso α ↔ K.isofibrations t.left ∧ IsRepresentableEquivalence t.left) := by
  intro b a α q p _
  obtain ⟨r, hr⟩ := Quotient.exists_rep (RepresentationMaps.right K b a α)
  obtain ⟨P, l, t, h⟩ := span K b a α r hr.symm
  exact ⟨r, P, l, t, (RepresentationMaps.right_pasting K b a α r).mp hr.symm, h⟩

private theorem sliceIso {B : C} {p q : K.Slice B} (m n : p ⟶ q) :
    Nonempty (ofHom m ≅ ofHom n) ↔
      ∃ e : ofHom m.left ≅ ofHom n.left, e.hom ▷ ofHom q.projection =
        eqToHom (show ofHom m.left ≫ ofHom q.projection = ofHom n.left ≫ ofHom q.projection
          from (Slice.triangle m).trans (Slice.triangle n).symm) := by
  constructor
  · rintro ⟨i⟩
    exact ⟨(Slice.ambient p q).mapIso i, Slice.ambient_over i.hom⟩
  · rintro ⟨e, he⟩
    let F := Slice.comparisonHom p q
    let : F.Full := Slice.comparisonHom_full p q
    let : F.ReflectsIsomorphisms := Slice.comparisonHom_reflectsIsomorphisms p q
    let i : F.obj (ofHom m) ≅ F.obj (ofHom n) :=
      { hom := ⟨e.hom, he⟩
        inv := ⟨e.inv, by
          change (Bicategory.whiskerRightIso e (ofHom q.projection)).inv = _
          apply Iso.inv_ext
          change e.hom ▷ ofHom q.projection ≫ _ = _
          erw [he, eqToHom_trans, eqToHom_refl]⟩
        hom_inv_id := StrictSlice.cell_ext e.hom_inv_id
        inv_hom_id := StrictSlice.cell_ext e.inv_hom_id }
    obtain ⟨a, ha⟩ := F.map_surjective i.hom
    have : IsIso (F.map a) := by rw [ha]; exact i.isIso_hom
    exact ⟨@asIso _ _ _ _ a (isIso_of_reflects_iso a F)⟩

include K in
private theorem pair_iff {U V W Z : C} [HasBinaryProducts C] {s t : of W ⟶ of Z}
    (τ : s ⟶ t) (d : Z ⟶ U ⨯ V) (e : s ≫ ofHom d = t ≫ ofHom d) :
    τ ▷ ofHom d = eqToHom e ↔
      (τ ▷ (ofHom d ≫ ofHom prod.fst) = eqToHom (by rw [← Bicategory.Strict.assoc,
        ← Bicategory.Strict.assoc, e]) ∧
      τ ▷ (ofHom d ≫ ofHom prod.snd) = eqToHom (by rw [← Bicategory.Strict.assoc,
        ← Bicategory.Strict.assoc, e])) := by
  constructor
  · intro h
    exact ⟨whiskerRight_comp_eqToHom τ _ _ e h _, whiskerRight_comp_eqToHom τ _ _ e h _⟩
  · rintro ⟨h₁, h₀⟩
    apply (Arrow.mk_inj _ _).mp
    apply product_arrow_ext K
    · rw [← arrow_mk_whiskerRight_comp, h₁, Bicategory.eqToHom_whiskerRight]
      apply (Arrow.mk_eq_mk_iff _ _).mpr
      exact ⟨(Bicategory.Strict.assoc _ _ _).symm, (Bicategory.Strict.assoc _ _ _).symm,
        by simp only [eqToHom_trans]⟩
    · rw [← arrow_mk_whiskerRight_comp, h₀, Bicategory.eqToHom_whiskerRight]
      apply (Arrow.mk_eq_mk_iff _ _).mpr
      exact ⟨(Bicategory.Strict.assoc _ _ _).symm, (Bicategory.Strict.assoc _ _ _).symm,
        by simp only [eqToHom_trans]⟩

private theorem changeLeg {U V W : C} {s t : of W ⟶ of V} (τ : s ⟶ t)
    {p q : of V ⟶ of U} (w : p = q) {h : s ≫ p = t ≫ p} {k : s ≫ q = t ≫ q} :
    τ ▷ p = eqToHom h ↔ τ ▷ q = eqToHom k := by
  subst q
  rfl

/-- The fibered isomorphism class used in the section criterion is
exactly the one in the classification of comma maps by pasting. -/
theorem fibered (r t : Maps) :
    Nonempty (ofHom (M r) ≅ ofHom (M t)) ↔
      CommaFiberedIso K (𝟙 A) a q₀ q₁ r t := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  rw [sliceIso K (M r) (M t)]
  apply exists_congr
  intro e
  refine (pair_iff K e.hom (commaProjection K (𝟙 A) a) _).trans ?_
  have u : ofHom (commaProjection K (𝟙 A) a) ≫ ofHom prod.fst =
      ofHom (commaP1 K (𝟙 A) a) := commaProjection_fst K
  have v : ofHom (commaProjection K (𝟙 A) a) ≫ ofHom prod.snd =
      ofHom (commaP0 K (𝟙 A) a) := commaProjection_snd K
  rw [and_comm]
  exact and_congr (changeLeg e.hom v) (changeLeg e.hom u)

end LeanFormalizations.InfinityCosmos.PostcompositionSpan
