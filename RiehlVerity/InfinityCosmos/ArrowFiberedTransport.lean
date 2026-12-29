module

public import LeanFormalizations.InfinityCosmos.ArrowClassification
public import RiehlVerity.InfinityCosmos.ArrowEndpointPair
public import RiehlVerity.InfinityCosmos.ArrowPastingFactorization
public import RiehlVerity.InfinityCosmos.SliceComparison

/-!
# Transport of the weak universal property of arrow objects

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.2.10, first assertion and proof, pp. 71–72](https://math.jhu.edu/~eriehl/elements.pdf#page=85).
For an equivalence over the ordered endpoints, the forward map encodes a 2-cell
by whiskering the generic arrow and transporting its endpoints. The induced pasting
functor factors through postcomposition with the forward map and the generic
pasting functor. The former is an equivalence of categories, which gives fullness
and conservativity of the composite. The fibered counit makes the two pastings
strictly equal, which gives surjectivity on objects of the composite.

The proof uses Mathlib's
[arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L74-L79)
and [equality of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L143)
by Markus Himmel (copyright (c) 2020 Markus Himmel).
The [left identity whiskering formula](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L81-L84),
[right whiskering along a composite](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L101-L105),
[postcomposition functors and their associator](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L495),
and [right unitor natural isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L518-L522)
are by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno).
The [strict associator and unitor formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L55)
and [right whiskering of a transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L74-L78)
are by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno).
The [composition of transports](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L57-L62),
[transport isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
and [congruence on objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L276-L278)
are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
The [action of functors on isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L481-L487)
and [criterion for a functor to be an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Equivalence.lean#L588-L610)
are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
[Composition of full functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L357-L358)
is by Kim Morrison (copyright (c) 2018 Kim Morrison).
[Reflection of isomorphisms by fully faithful functors and by composites](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L51-L65)
is by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta).
The [binary product lift and its projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L82-L104)
and [composition law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L135-L140)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
The [bicategorical adjoint equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L252)
is by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet
open scoped Bicategory Simplicial

universe w v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

private theorem postcomp_isEquivalence {B : Type u} [Bicategory.{w, v} B]
    {E T : B} (X : B) {h : E ⟶ T} {g : T ⟶ E}
    (η : 𝟙 E ≅ h ≫ g) (θ : g ≫ h ≅ 𝟙 T) :
    (Bicategory.postcomp X h).IsEquivalence :=
  Functor.IsEquivalence.mk' (Bicategory.postcomp X g)
    ((Bicategory.rightUnitorNatIso X E).symm ≪≫
      (Bicategory.postcomposing X E E).mapIso η ≪≫
      (Bicategory.associatorNatIsoLeft X h g).symm)
    (Bicategory.associatorNatIsoLeft X g h ≪≫
      (Bicategory.postcomposing X T T).mapIso θ ≪≫ Bicategory.rightUnitorNatIso X T)

private theorem whiskerRight_eqToHom_of_comp {B : Type u} [Bicategory.{w, v} B]
    [Bicategory.Strict B] {W X Y Z : B} {f g : W ⟶ X} (τ : f ⟶ g)
    (p : X ⟶ Y) (q : Y ⟶ Z) (e : f ≫ p = g ≫ p) (h : τ ▷ p = eqToHom e) :
    τ ▷ (p ≫ q) = eqToHom
      ((Bicategory.Strict.assoc f p q).symm.trans
        ((congrArg (· ≫ q) e).trans (Bicategory.Strict.assoc g p q))) := by
  simp only [Bicategory.whiskerRight_comp, Bicategory.Strict.associator_eqToIso, eqToIso.inv,
    eqToIso.hom, h, Bicategory.eqToHom_whiskerRight, eqToHom_trans]

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

variable (K : InfinityCosmos C) {A E : C} [HasBinaryProduct A A]

local notation "T" => K.cotensor Δ[1] A
local notation "p₁" => SimplicialCotensor.intervalEndpoint T 1
local notation "p₀" => SimplicialCotensor.intervalEndpoint T 0
local notation "κ" => SimplicialCotensor.genericArrow T
local notation "R" => Slice.mk (prod.lift p₁ p₀) (K.isofibration_intervalEndpointPair A)

private theorem counit_pasting_eq {P : K.Slice (A ⨯ A)}
    (equiv : Bicategory.Equivalence (of P) (of R)) :
    ((T).genericArrowPasting (T).obj).obj (ofHom equiv.inv.left ≫ ofHom equiv.hom.left) =
      ((T).genericArrowPasting (T).obj).obj (𝟙 (of (T).obj)) := by
  let θ : (ofHom equiv.inv.left ≫ ofHom equiv.hom.left) ≅ 𝟙 (of (T).obj) :=
    (Slice.ambient R R).mapIso equiv.counit
  let p : of (T).obj ⟶ of (A ⨯ A) := ofHom (prod.lift p₁ p₀)
  have hOver : θ.hom ▷ p = eqToHom _ := Slice.ambient_over equiv.counit.hom
  apply (arrowFiberedIso_iff_genericArrowPasting_obj_eq K (T).obj A).mp
  refine ⟨θ, ?_⟩
  have hProj (q : of (A ⨯ A) ⟶ of A) {r : of (T).obj ⟶ of A} (hr : p ≫ q = r) :
      ∃ e', θ.hom ▷ r = eqToHom e' := by
    subst r
    exact ⟨_, whiskerRight_eqToHom_of_comp θ.hom p q _ hOver⟩
  obtain ⟨e₀, h₀⟩ := hProj (ofHom prod.snd) (r := ofHom p₀) (prod.lift_snd p₁ p₀)
  obtain ⟨e₁, h₁⟩ := hProj (ofHom prod.fst) (r := ofHom p₁) (prod.lift_fst p₁ p₀)
  exact ⟨e₀, e₁, h₀, h₁⟩

/-- Pasting with any 2-cell represented by the forward map of a fibered equivalence to the chosen
interval cotensor is smothering. -/
theorem arrowFiberedTransport_isSmothering {e₀ e₁ : E ⟶ A}
    (he : K.isofibrations (prod.lift e₁ e₀))
    (equiv : Bicategory.Equivalence (of (Slice.mk (prod.lift e₁ e₀) he)) (of R))
    (ε : ofHom e₀ ⟶ ofHom e₁) (hε : Arrow.mk ε = Arrow.mk (ofHom equiv.hom.left ◁ κ)) :
    ∀ X : C, IsSmothering (arrowPasting (of X) ε) := by
  let h : of E ⟶ of (T).obj := ofHom equiv.hom.left
  let g : of (T).obj ⟶ of E := ofHom equiv.inv.left
  intro X
  rw [genericArrowPasting_factorization K X A h hε]
  have : (Bicategory.postcomp (of X) h).IsEquivalence :=
    postcomp_isEquivalence (of X) ((Slice.ambient _ _).mapIso equiv.unit)
      ((Slice.ambient _ _).mapIso equiv.counit)
  have hGeneric := K.genericArrowPasting_isSmothering X A
  have := hGeneric.full
  have := hGeneric.reflectsIsomorphisms
  refine { surjective := ?_, full := inferInstance, reflectsIsomorphisms := inferInstance }
  intro α
  obtain ⟨f, hf⟩ := hGeneric.surjective α
  have hId : Arrow.mk ((𝟙 (of (T).obj)) ◁ κ) = Arrow.mk κ := by
    refine (Arrow.mk_eq_mk_iff _ _).mpr
      ⟨Bicategory.Strict.id_comp _, Bicategory.Strict.id_comp _, ?_⟩
    simpa only [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv] using
      Bicategory.id_whiskerLeft κ
  -- The fibered counit identifies the pasted arrows as objects.
  have hComp : Arrow.mk ((g ≫ h) ◁ κ) = Arrow.mk κ :=
    (counit_pasting_eq K equiv).trans hId
  have hFact := genericArrowPasting_factorization K X A (g ≫ h) hComp.symm
  rw [arrowPasting_genericArrow] at hFact
  have hObj : ((T).genericArrowPasting X).obj f =
      ((T).genericArrowPasting X).obj (f ≫ (g ≫ h)) :=
    Functor.congr_obj hFact f
  refine ⟨f ≫ g, ?_⟩
  change ((T).genericArrowPasting X).obj ((f ≫ g) ≫ h) = α
  rw [Bicategory.Strict.assoc, ← hObj, hf]

/-- The forward map of a fibered equivalence to the chosen interval cotensor encodes a 2-cell
between the given endpoints, with the weak universal property of arrows. -/
theorem arrowFiberedTransport {e₀ e₁ : E ⟶ A}
    (he : K.isofibrations (prod.lift e₁ e₀))
    (equiv : Bicategory.Equivalence (of (Slice.mk (prod.lift e₁ e₀) he)) (of R)) :
    ∃ ε : ofHom e₀ ⟶ ofHom e₁, Arrow.mk ε = Arrow.mk (ofHom equiv.hom.left ◁ κ) ∧
      ∀ X : C, IsSmothering (arrowPasting (of X) ε) := by
  let h : E ⟶ (T).obj := equiv.hom.left
  have hOver : h ≫ prod.lift p₁ p₀ = prod.lift e₁ e₀ := Slice.triangle equiv.hom
  have hEndpoints : prod.lift (h ≫ p₁) (h ≫ p₀) = prod.lift e₁ e₀ :=
    (prod.comp_lift h p₁ p₀).symm.trans hOver
  have h₀ : ofHom e₀ = ofHom h ≫ ofHom p₀ := by
    change e₀ = h ≫ p₀
    simpa only [prod.lift_snd] using
      (congrArg (fun q : E ⟶ A ⨯ A => q ≫ prod.snd) hEndpoints).symm
  have h₁ : ofHom e₁ = ofHom h ≫ ofHom p₁ := by
    change e₁ = h ≫ p₁
    simpa only [prod.lift_fst] using
      (congrArg (fun q : E ⟶ A ⨯ A => q ≫ prod.fst) hEndpoints).symm
  let ε := eqToHom h₀ ≫ (ofHom h ◁ κ) ≫ eqToHom h₁.symm
  have hε : Arrow.mk ε = Arrow.mk (ofHom h ◁ κ) :=
    (Arrow.mk_eq_mk_iff _ _).mpr ⟨h₀, h₁, rfl⟩
  exact ⟨ε, hε, arrowFiberedTransport_isSmothering K he equiv ε hε⟩

end LeanFormalizations.InfinityCosmos
