module

public import RiehlVerity.InfinityCosmos.FiberedEquivalence
public import RiehlVerity.InfinityCosmos.LeftLiftingCommaMap

/-!
# The comma equivalence induced by an absolute left lifting

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Definition 2.3.5, p. 51](https://math.jhu.edu/~eriehl/elements.pdf#page=65),
[duality before Theorem 3.5.3 and equation (3.5.4), p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97),
and [equation (3.5.5) and its proof, p. 84](https://math.jhu.edu/~eriehl/elements.pdf#page=98).
We prove the forward implication of the left dual of Theorem 3.5.3. The factorization
of the target comma cone gives an inverse to the comparison up to isomorphisms over both
projections. Proposition 3.6.4(ii) then gives an equivalence in the homotopy 2-category
of the enriched slice with the specified comparison as its forward arrow.

We use Mathlib's
[left lifts and their restrictions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L174-L234)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno),
[whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L116)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strictness laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[bicategorical equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L257)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
We also use
[arrow objects and their injectivity at fixed endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L102)
and [transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
by Markus Himmel (copyright (c) 2020 Markus Himmel),
[equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [equality isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton),
[isomorphism identities and symmetry](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L54-L90)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison),
[cancellation by monomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Basic.lean#L316-L334)
by Stephen Morgan, Kim Morrison, Johannes Hölzl and Reid Barton
(copyright (c) 2017 Kim Morrison),
[binary product projections and extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L50-L104)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison),
[quotient representatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Quot.lean#L359-L380)
by Johannes Hölzl (copyright (c) 2017 Johannes Hölzl),
[injectivity and surjectivity of a bijection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Basic.lean#L185-L189)
by Johannes Hölzl and Mario Carneiro (copyright (c) 2016 Johannes Hölzl), and
[the inverse law for an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L247)
by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Bicategory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting

private theorem arrow_mk_whiskerLeft_inverse {L : Type*} [Bicategory L] [Bicategory.Strict L]
    {U V W : L} {b c : V ⟶ W} (y : U ⟶ V) (z : V ⟶ U) (δ : b ⟶ c)
    (hz : Arrow.mk ((z ≫ y) ◁ δ) = Arrow.mk δ) :
    Arrow.mk (((y ≫ z) ≫ y) ◁ δ) = Arrow.mk (((𝟙 U) ≫ y) ◁ δ) := by
  let paste (k : U ⟶ V) : Arrow (U ⟶ W) := Arrow.mk (k ◁ δ)
  calc
    _ = paste (y ≫ (z ≫ y)) := congrArg paste (Bicategory.Strict.assoc y z y)
    _ = paste y := by
      change Arrow.mk ((y ≫ (z ≫ y)) ◁ δ) = Arrow.mk (y ◁ δ)
      rw [Bicategory.comp_whiskerLeft y (z ≫ y) δ]
      simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
        Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
      let whisker (ξ : Arrow (V ⟶ W)) : Arrow (U ⟶ W) := Arrow.mk (y ◁ ξ.hom)
      exact congrArg whisker hz
    _ = _ := congrArg paste (Bicategory.Strict.id_comp y).symm

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]

section

variable (K : InfinityCosmos D) {U V W X : D} (u : U ⟶ W) (v : V ⟶ W)

private theorem arrow_mk_commaPastedCell {c : of X ⟶ of U} {b : of X ⟶ of V}
    (a : CommaMap K u v c b) :
    Arrow.mk (commaPastedCell K u v c b a) = Arrow.mk (a.hom ◁ commaCell K u v) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ commaCell K u v) _

private noncomputable def identityCommaMap : CommaMap K u v (ofHom (commaP0 K u v)) (ofHom (commaP1 K u v)) where
  hom := 𝟙 (of (comma K u v))
  fac₀ := Bicategory.Strict.id_comp _
  fac₁ := Bicategory.Strict.id_comp _

private theorem identityCommaMap_pastedCell :
    commaPastedCell K u v (ofHom (commaP0 K u v)) (ofHom (commaP1 K u v))
      (identityCommaMap K u v) = commaCell K u v := by
  apply (Arrow.mk_inj _ _).1
  rw [arrow_mk_commaPastedCell]
  change Arrow.mk ((𝟙 (of (comma K u v))) ◁ commaCell K u v) = _
  simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  rfl

end

variable {A B C X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (ℓ : C ⟶ B)
variable (η : ofHom g ⟶ ofHom ℓ ≫ ofHom f)
variable (h : Nonempty (LeftLift.IsAbsKan (LeftLift.mk (ofHom ℓ) η)))

local notation "S" => of (comma K ℓ (𝟙 B))
local notation "Q" => of (comma K g f)
local notation "p₀" => ofHom (commaP0 K ℓ (𝟙 B))
local notation "p₁" => ofHom (commaP1 K ℓ (𝟙 B))
local notation "q₀" => ofHom (commaP0 K g f)
local notation "q₁" => ofHom (commaP1 K g f)
local notation "t" => LeftLift.mk (ofHom ℓ) η

include h in
private theorem leftFactor_bijective (c : of X ⟶ of C) (b : of X ⟶ of B) :
    Function.Bijective (leftFactor t c b) :=
  (isAbsKan_iff_bijective_leftFactor t).1 h (of X) c b

private noncomputable def commaFactor : q₀ ≫ ofHom ℓ ⟶ q₁ :=
  ((leftFactor_bijective f g ℓ η h q₀ q₁).surjective (commaCell K g f)).choose

/-- Realize the factorization of the target comma cone through the absolute left lifting. -/
noncomputable def leftLiftingCommaInverse : CommaMap K ℓ (𝟙 B) q₀ q₁ :=
  ((commaClassification K ℓ (𝟙 B) q₀ q₁).symm
    (commaFactor K f g ℓ η h ≫ (ρ_ q₁).inv)).out

local notation "z" => leftLiftingCommaInverse K f g ℓ η h

/-- The left dual of equation (3.5.5). The target comma cell is recovered by
pasting the classified cell of the inverse with the right unitor and the lifting cell. -/
theorem leftLiftingCommaInverse_factor :
    leftFactor t q₀ q₁ (commaPastedCell K ℓ (𝟙 B) q₀ q₁ z ≫ (ρ_ q₁).hom) =
      commaCell K g f := by
  have hz : commaPastedCell K ℓ (𝟙 B) q₀ q₁ z =
      commaFactor K f g ℓ η h ≫ (ρ_ q₁).inv := by
    rw [← commaClassification_mk, leftLiftingCommaInverse, Quotient.out_eq,
      Equiv.apply_symm_apply]
    rfl
  have hζ : (commaFactor K f g ℓ η h ≫ (ρ_ q₁).inv) ≫ (ρ_ q₁).hom =
      commaFactor K f g ℓ η h := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hcell := (congrArg (fun β => β ≫ (ρ_ q₁).hom) hz).trans hζ
  exact (congrArg (leftFactor t q₀ q₁) hcell).trans
    ((leftFactor_bijective f g ℓ η h q₀ q₁).surjective (commaCell K g f)).choose_spec

variable (y : CommaMap K g f (ofHom (commaP0 K ℓ (𝟙 B))) (ofHom (commaP1 K ℓ (𝟙 B))))
variable (hy : commaPastedCell K g f (ofHom (commaP0 K ℓ (𝟙 B)))
  (ofHom (commaP1 K ℓ (𝟙 B))) y = leftLiftingCommaCell K f g ℓ η)

include hy in
private theorem inverse_comp_pastedCell :
    commaPastedCell K g f q₀ q₁ (leftLiftingCommaMapComp K f g ℓ z y) = commaCell K g f :=
  (leftLiftingCommaMapComp_pastedCell_of_realization K f g ℓ η z y hy).trans
    (leftLiftingCommaInverse_factor K f g ℓ η h)

include hy in
private theorem left_inverse_pastedCell (a : CommaMap K ℓ (𝟙 B) p₀ p₁)
    (ha : a.hom = y.hom ≫ (z).hom) :
    commaPastedCell K ℓ (𝟙 B) p₀ p₁ a = commaCell K ℓ (𝟙 B) := by
  -- Compare the two source cells after further composition with the comparison map.
  have heq : commaPastedCell K g f p₀ p₁ (leftLiftingCommaMapComp K f g ℓ a y) =
      commaPastedCell K g f p₀ p₁ (leftLiftingCommaMapComp K f g ℓ
        (identityCommaMap K ℓ (𝟙 B)) y) := by
    apply (Arrow.mk_inj _ _).1
    rw [arrow_mk_commaPastedCell, arrow_mk_commaPastedCell]
    change Arrow.mk ((a.hom ≫ y.hom) ◁ commaCell K g f) =
      Arrow.mk (((𝟙 S) ≫ y.hom) ◁ commaCell K g f)
    rw [ha]
    apply arrow_mk_whiskerLeft_inverse
    exact (arrow_mk_commaPastedCell K g f (leftLiftingCommaMapComp K f g ℓ z y)).symm.trans
      (congrArg Arrow.mk (inverse_comp_pastedCell K f g ℓ η h y hy))
  rw [leftLiftingCommaMapComp_pastedCell_of_realization K f g ℓ η _ y hy,
    leftLiftingCommaMapComp_pastedCell_of_realization K f g ℓ η _ y hy,
    identityCommaMap_pastedCell] at heq
  exact (cancel_mono (ρ_ p₁).hom).1 ((leftFactor_bijective f g ℓ η h p₀ p₁).injective heq)

include hy in
/-- For every realization of the left dual of (3.5.4), the two composites with the
constructed inverse are isomorphic to the identities over both comma projections. -/
theorem leftLiftingCommaInverse_isos_of_realization :
    ∃ (ε : (z).hom ≫ y.hom ≅ 𝟙 Q) (ι : y.hom ≫ (z).hom ≅ 𝟙 S),
      ε.hom ▷ q₀ = eqToHom (show ((z).hom ≫ y.hom) ≫ q₀ = 𝟙 Q ≫ q₀ by
        rw [Bicategory.Strict.assoc, y.fac₀, (z).fac₀, Bicategory.Strict.id_comp]) ∧
      ε.hom ▷ q₁ = eqToHom (show ((z).hom ≫ y.hom) ≫ q₁ = 𝟙 Q ≫ q₁ by
        rw [Bicategory.Strict.assoc, y.fac₁, (z).fac₁, Bicategory.Strict.id_comp]) ∧
      ι.hom ▷ p₀ = eqToHom (show (y.hom ≫ (z).hom) ≫ p₀ = 𝟙 S ≫ p₀ by
        rw [Bicategory.Strict.assoc, (z).fac₀, y.fac₀, Bicategory.Strict.id_comp]) ∧
      ι.hom ▷ p₁ = eqToHom (show (y.hom ≫ (z).hom) ≫ p₁ = 𝟙 S ≫ p₁ by
        rw [Bicategory.Strict.assoc, (z).fac₁, y.fac₁, Bicategory.Strict.id_comp]) := by
  have hε := (commaFiberedIso_iff_commaPastedCell_eq K g f q₀ q₁
    (a := leftLiftingCommaMapComp K f g ℓ z y) (a' := identityCommaMap K g f)).2
    ((inverse_comp_pastedCell K f g ℓ η h y hy).trans (identityCommaMap_pastedCell K g f).symm)
  let a : CommaMap K ℓ (𝟙 B) p₀ p₁ :=
    ⟨y.hom ≫ (z).hom, by rw [Bicategory.Strict.assoc, (z).fac₀, y.fac₀],
      by rw [Bicategory.Strict.assoc, (z).fac₁, y.fac₁]⟩
  have hι := (commaFiberedIso_iff_commaPastedCell_eq K ℓ (𝟙 B) p₀ p₁
    (a := a) (a' := identityCommaMap K ℓ (𝟙 B))).2
    ((left_inverse_pastedCell K f g ℓ η h y hy a rfl).trans
      (identityCommaMap_pastedCell K ℓ (𝟙 B)).symm)
  obtain ⟨ε, hε₀, hε₁⟩ := hε
  obtain ⟨ι, hι₀, hι₁⟩ := hι
  exact ⟨ε, ι, hε₀, hε₁, hι₀, hι₁⟩

/-- Regard a realization of the comparison as a morphism in the enriched slice over
the ordered product `B × C`. -/
@[expose] noncomputable def leftLiftingCommaSliceHomOfRealization :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    leftRepresentation K ℓ ⟶ commaSlice K g f := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let m : comma K ℓ (𝟙 B) ⟶ comma K g f := y.hom
  refine Slice.homMk m ?_
  change m ≫ commaProjection K g f = commaProjection K ℓ (𝟙 B)
  rw [commaProjection_eq_prod_lift K g f, commaProjection_eq_prod_lift K ℓ (𝟙 B)]
  apply prod.hom_ext (X := B) (Y := C)
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    exact y.fac₁
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd]
    exact y.fac₀

/-- The underlying map of the realized comparison in the slice is the given map. -/
@[simp] theorem leftLiftingCommaSliceHomOfRealization_left :
    (leftLiftingCommaSliceHomOfRealization K f g ℓ y).left = y.hom :=
  rfl

include h hy in
/-- The forward implication of the left dual of Theorem 3.5.3. The equivalence is in the
homotopy 2-category of the enriched slice, with the specified realization as its forward arrow. -/
theorem leftLiftingCommaSliceEquivalence_of_realization :
    ∃ e : Bicategory.Equivalence (of (leftRepresentation K ℓ)) (of (commaSlice K g f)),
      e.hom = ofHom (leftLiftingCommaSliceHomOfRealization K f g ℓ y) := by
  obtain ⟨ε, ι, _, _, _, _⟩ := leftLiftingCommaInverse_isos_of_realization K f g ℓ η h y hy
  obtain ⟨_, e, _, _, _, he, _, _⟩ :=
    Slice.reflectsEquivalence (leftLiftingCommaSliceHomOfRealization K f g ℓ y) ι.symm ε
  exact ⟨e, he⟩

include h in
/-- The forward implication of the left dual of Theorem 3.5.3 for the chosen comparison. -/
theorem leftLiftingCommaSliceEquivalence :
    ∃ e : Bicategory.Equivalence (of (leftRepresentation K ℓ)) (of (commaSlice K g f)),
      e.hom = ofHom (leftLiftingCommaSliceHom K f g ℓ η) :=
  leftLiftingCommaSliceEquivalence_of_realization K f g ℓ η h (leftLiftingCommaMap K f g ℓ η)
    (leftLiftingCommaMap_pastedCell K f g ℓ η)

end LeanFormalizations.InfinityCosmos
