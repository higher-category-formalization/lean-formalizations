module

public import RiehlVerity.InfinityCosmos.FiberedEquivalence
public import RiehlVerity.InfinityCosmos.RightLiftingCommaMap

/-!
# The comma equivalence induced by an absolute right lifting

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Theorem 3.5.3, forward implication, p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97)
and [equation (3.5.5) and its proof, p. 84](https://math.jhu.edu/~eriehl/elements.pdf#page=98).
The factorization of the comma cone induces an inverse to the comparison map up to
isomorphisms preserving both projections. Reflection then gives an equivalence whose forward
arrow is the comparison in the homotopy 2-category of the enriched slice, by Proposition 3.6.4(ii).

We use Mathlib's
[right lifts and their restrictions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L399)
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
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton),
[isomorphism identities and symmetry](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L54-L90)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison),
[cancellation by epimorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Basic.lean#L316-L334)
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

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (r : C ⟶ B)
variable (ρ : ofHom r ≫ ofHom f ⟶ ofHom g)
variable (h : Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom r) ρ)))

local notation "S" => of (comma K (𝟙 B) r)
local notation "Q" => of (comma K f g)
local notation "p₀" => ofHom (commaP0 K (𝟙 B) r)
local notation "p₁" => ofHom (commaP1 K (𝟙 B) r)
local notation "q₀" => ofHom (commaP0 K f g)
local notation "q₁" => ofHom (commaP1 K f g)
local notation "t" => RightLift.mk (ofHom r) ρ

private theorem arrow_mk_commaPastedCell {b : of X ⟶ of B} {c : of X ⟶ of C}
    (a : CommaMap K f g b c) :
    Arrow.mk (commaPastedCell K f g b c a) = Arrow.mk (a.hom ◁ commaCell K f g) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ commaCell K f g) _

private noncomputable def identityCommaMap : CommaMap K f g q₀ q₁ where
  hom := 𝟙 Q
  fac₀ := Bicategory.Strict.id_comp q₀
  fac₁ := Bicategory.Strict.id_comp q₁

private theorem identityCommaMap_pastedCell :
    commaPastedCell K f g q₀ q₁ (identityCommaMap K f g) = commaCell K f g := by
  apply (Arrow.mk_inj _ _).1
  rw [arrow_mk_commaPastedCell]
  change Arrow.mk ((𝟙 Q) ◁ commaCell K f g) = _
  simp only [Bicategory.id_whiskerLeft, Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  rfl

include h in
private theorem rightFactor_bijective (b : of X ⟶ of B) (c : of X ⟶ of C) :
    Function.Bijective (rightFactor t c b) :=
  (isAbsKan_iff_bijective_rightFactor t).1 h (of X) c b

private noncomputable def commaFactor : q₀ ⟶ q₁ ≫ ofHom r :=
  ((rightFactor_bijective f g r ρ h q₀ q₁).surjective (commaCell K f g)).choose

/-- Realize the factorization of the target comma cone through the absolute right lifting. -/
noncomputable def rightLiftingCommaInverse : CommaMap K (𝟙 B) r q₀ q₁ :=
  ((commaClassification K (𝟙 B) r q₀ q₁).symm
    ((ρ_ q₀).hom ≫ commaFactor K f g r ρ h)).out

local notation "z" => rightLiftingCommaInverse K f g r ρ h

/-- Equation (3.5.5). The actual target comma cell is the pasting of the triangle classified
by the inverse map with the absolute right lifting cell. -/
theorem rightLiftingCommaInverse_factor :
    rightFactor t q₁ q₀ ((ρ_ q₀).inv ≫ commaPastedCell K (𝟙 B) r q₀ q₁ z) =
      commaCell K f g := by
  have hz : commaPastedCell K (𝟙 B) r q₀ q₁ z =
      (ρ_ q₀).hom ≫ commaFactor K f g r ρ h := by
    rw [← commaClassification_mk, rightLiftingCommaInverse, Quotient.out_eq, Equiv.apply_symm_apply]
    rfl
  rw [hz, Iso.inv_hom_id_assoc]
  exact ((rightFactor_bijective f g r ρ h q₀ q₁).surjective (commaCell K f g)).choose_spec

variable (y : CommaMap K f g (ofHom (commaP0 K (𝟙 B) r)) (ofHom (commaP1 K (𝟙 B) r)))
variable (hy : commaPastedCell K f g (ofHom (commaP0 K (𝟙 B) r))
  (ofHom (commaP1 K (𝟙 B) r)) y = rightLiftingCommaCell K f g r ρ)

include hy in
private theorem inverse_comp_pastedCell :
    commaPastedCell K f g q₀ q₁ (rightLiftingCommaMapComp K f g r z y) = commaCell K f g :=
  (rightLiftingCommaMapComp_pastedCell_of_realization K f g r ρ z y hy).trans
    (rightLiftingCommaInverse_factor K f g r ρ h)

include hy in
private theorem left_inverse_pastedCell (a : CommaMap K (𝟙 B) r p₀ p₁)
    (ha : a.hom = y.hom ≫ (z).hom) :
    commaPastedCell K (𝟙 B) r p₀ p₁ a = commaCell K (𝟙 B) r := by
  have heq : commaPastedCell K f g p₀ p₁ (rightLiftingCommaMapComp K f g r a y) =
      commaPastedCell K f g p₀ p₁ (rightLiftingCommaMapComp K f g r
        (identityCommaMap K (𝟙 B) r) y) := by
    apply (Arrow.mk_inj _ _).1
    rw [arrow_mk_commaPastedCell, arrow_mk_commaPastedCell]
    change Arrow.mk ((a.hom ≫ y.hom) ◁ commaCell K f g) =
      Arrow.mk (((𝟙 S) ≫ y.hom) ◁ commaCell K f g)
    rw [ha]
    apply arrow_mk_whiskerLeft_inverse
    exact (arrow_mk_commaPastedCell K f g (rightLiftingCommaMapComp K f g r z y)).symm.trans
      (congrArg Arrow.mk (inverse_comp_pastedCell K f g r ρ h y hy))
  rw [rightLiftingCommaMapComp_pastedCell_of_realization K f g r ρ _ y hy,
    rightLiftingCommaMapComp_pastedCell_of_realization K f g r ρ _ y hy,
    identityCommaMap_pastedCell] at heq
  exact (cancel_epi (ρ_ p₀).inv).1 ((rightFactor_bijective f g r ρ h p₀ p₁).injective heq)

include hy in
/-- The inverse constructed by (3.5.5) is an inverse up to isomorphisms over the two comma
projections, for every realization of (3.5.4). -/
theorem rightLiftingCommaInverse_isos_of_realization :
    ∃ (ε : (z).hom ≫ y.hom ≅ 𝟙 Q) (ι : y.hom ≫ (z).hom ≅ 𝟙 S),
      ε.hom ▷ q₀ = eqToHom (show ((z).hom ≫ y.hom) ≫ q₀ = 𝟙 Q ≫ q₀ by
        rw [Bicategory.Strict.assoc, y.fac₀, (z).fac₀, Bicategory.Strict.id_comp]) ∧
      ε.hom ▷ q₁ = eqToHom (show ((z).hom ≫ y.hom) ≫ q₁ = 𝟙 Q ≫ q₁ by
        rw [Bicategory.Strict.assoc, y.fac₁, (z).fac₁, Bicategory.Strict.id_comp]) ∧
      ι.hom ▷ p₀ = eqToHom (show (y.hom ≫ (z).hom) ≫ p₀ = 𝟙 S ≫ p₀ by
        rw [Bicategory.Strict.assoc, (z).fac₀, y.fac₀, Bicategory.Strict.id_comp]) ∧
      ι.hom ▷ p₁ = eqToHom (show (y.hom ≫ (z).hom) ≫ p₁ = 𝟙 S ≫ p₁ by
        rw [Bicategory.Strict.assoc, (z).fac₁, y.fac₁, Bicategory.Strict.id_comp]) := by
  have hε := (commaFiberedIso_iff_commaPastedCell_eq K f g q₀ q₁
    (a := rightLiftingCommaMapComp K f g r z y) (a' := identityCommaMap K f g)).2
    ((inverse_comp_pastedCell K f g r ρ h y hy).trans (identityCommaMap_pastedCell K f g).symm)
  let a : CommaMap K (𝟙 B) r p₀ p₁ :=
    ⟨y.hom ≫ (z).hom, by rw [Bicategory.Strict.assoc, (z).fac₀, y.fac₀],
      by rw [Bicategory.Strict.assoc, (z).fac₁, y.fac₁]⟩
  have hι := (commaFiberedIso_iff_commaPastedCell_eq K (𝟙 B) r p₀ p₁
    (a := a) (a' := identityCommaMap K (𝟙 B) r)).2
    ((left_inverse_pastedCell K f g r ρ h y hy a rfl).trans
      (identityCommaMap_pastedCell K (𝟙 B) r).symm)
  obtain ⟨ε, hε₀, hε₁⟩ := hε
  obtain ⟨ι, hι₀, hι₁⟩ := hι
  exact ⟨ε, ι, hε₀, hε₁, hι₀, hι₁⟩

/-- Regard a realization of the comparison as a morphism in the enriched slice over
the ordered product `C × B`. -/
@[expose] noncomputable def rightLiftingCommaSliceHomOfRealization :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    rightRepresentation K r ⟶ commaSlice K f g := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let m : comma K (𝟙 B) r ⟶ comma K f g := y.hom
  refine Slice.homMk m ?_
  change m ≫ commaProjection K f g = commaProjection K (𝟙 B) r
  rw [commaProjection_eq_prod_lift K f g, commaProjection_eq_prod_lift K (𝟙 B) r]
  apply prod.hom_ext (X := C) (Y := B)
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    exact y.fac₁
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd]
    exact y.fac₀

/-- The underlying map of the realized comparison in the slice is the given map. -/
@[simp] theorem rightLiftingCommaSliceHomOfRealization_left :
    (rightLiftingCommaSliceHomOfRealization K f g r y).left = y.hom :=
  rfl

include h hy in
/-- The forward implication of Theorem 3.5.3 for any realization of the pasted cell.
The equivalence is in the homotopy 2-category of the enriched slice, with the specified
realization as its forward arrow. -/
theorem rightLiftingCommaSliceEquivalence_of_realization :
    ∃ e : Bicategory.Equivalence (of (rightRepresentation K r)) (of (commaSlice K f g)),
      e.hom = ofHom (rightLiftingCommaSliceHomOfRealization K f g r y) := by
  obtain ⟨ε, ι, _, _, _, _⟩ := rightLiftingCommaInverse_isos_of_realization K f g r ρ h y hy
  obtain ⟨_, e, _, _, _, he, _, _⟩ :=
    Slice.reflectsEquivalence (rightLiftingCommaSliceHomOfRealization K f g r y) ι.symm ε
  exact ⟨e, he⟩

include h in
/-- The forward implication of Theorem 3.5.3 for the chosen comparison of (3.5.4). -/
theorem rightLiftingCommaSliceEquivalence :
    ∃ e : Bicategory.Equivalence (of (rightRepresentation K r)) (of (commaSlice K f g)),
      e.hom = ofHom (rightLiftingCommaSliceHom K f g r ρ) :=
  rightLiftingCommaSliceEquivalence_of_realization K f g r ρ h (rightLiftingCommaMap K f g r ρ)
    (rightLiftingCommaMap_pastedCell K f g r ρ)

end LeanFormalizations.InfinityCosmos
