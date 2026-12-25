module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Equivalence

import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.Fin.Basic

/-!
# Representable equivalences in a bicategory

Riehl–Verity, Elements of ∞-Category Theory, Proposition B.6.1, printed p. 435.
A specified 1-cell has a two-sided inverse up to 2-isomorphism if and only if
its actual postcomposition functor on every hom-category is an equivalence.
The converse only uses essential surjectivity at the target and full
faithfulness at the source. The raw inverse and both comparison cells are
kept before optional adjointification.

The forward comparison uses the private generic construction in
`ArrowFiberedTransport.lean` (Shared `b3ce2f5e`, blob `9b951f25`).
The public criterion adds the converse and does not depend on that model-specific
module. It uses Mathlib's original bicategory postcomposition and comparison
isomorphisms (Yuma Mizuno, 2021), and ordinary functor equivalence and preimage
isomorphism APIs at `56a005855ea17e0b0958f73ec801ae140b0a1679` (Apache-2.0).
-/

public section

open CategoryTheory Bicategory

universe w v u

namespace LeanFormalizations.InfinityCosmos.RepresentableEquivalence

variable {B : Type u} [Bicategory.{w,v} B] {a b : B}

/-- Given invertible comparison cells, the actual postcomposition functor
is an equivalence. -/
theorem postcomp_isEquivalence_of_inverse (X : B) {f : a ⟶ b} {g : b ⟶ a}
    (η : 𝟙 a ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 b) :
    (postcomp X f).IsEquivalence :=
  Functor.IsEquivalence.mk' (postcomp X g)
    ((rightUnitorNatIso X a).symm ≪≫
      (postcomposing X a a).mapIso η ≪≫
      (associatorNatIsoLeft X f g).symm)
    (associatorNatIsoLeft X g f ≪≫
      (postcomposing X b b).mapIso ε ≪≫ rightUnitorNatIso X b)

/-- The target and source probes in the original proof suffice to construct
the inverse with its two actual invertible 2-cells. -/
theorem hasInverse_of_postcomp_tests (f : a ⟶ b)
    (hb : (postcomp b f).EssSurj) (haFull : (postcomp a f).Full)
    (haFaithful : (postcomp a f).Faithful) :
    ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) := by
  let g : b ⟶ a := (postcomp b f).objPreimage (𝟙 b)
  let ε : g ≫ f ≅ 𝟙 b := (postcomp b f).objObjPreimageIso (𝟙 b)
  let e : (postcomp a f).obj (𝟙 a) ≅ (postcomp a f).obj (f ≫ g) :=
    λ_ f ≪≫ (ρ_ f).symm ≪≫ whiskerLeftIso f ε.symm ≪≫ (α_ f g f).symm
  exact ⟨g, ⟨(postcomp a f).preimageIso e⟩, ⟨ε⟩⟩

/-- Proposition B.6.1, on the original supplied 1-cell and literal
postcomposition functors. -/
theorem hasInverse_iff_postcomp_isEquivalence (f : a ⟶ b) :
    (∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b)) ↔
        ∀ X : B, (postcomp X f).IsEquivalence := by
  constructor
  · rintro ⟨g, ⟨η⟩, ⟨ε⟩⟩ X
    exact postcomp_isEquivalence_of_inverse X η ε
  · intro h
    have := h a
    have := h b
    exact hasInverse_of_postcomp_tests f inferInstance inferInstance inferInstance

/-- The representable criterion also supplies an adjoint equivalence with
the same forward arrow, via the stock adjointification after constructing
the two invertible comparison cells. -/
theorem exists_adjointEquivalence_iff_postcomp (f : a ⟶ b) :
    (∃ e : Bicategory.Equivalence a b, e.hom = f) ↔
        ∀ X : B, (postcomp X f).IsEquivalence := by
  constructor
  · rintro ⟨e, rfl⟩ X
    exact postcomp_isEquivalence_of_inverse X e.unit e.counit
  · intro h
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (hasInverse_iff_postcomp_isEquivalence f).2 h
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩

end LeanFormalizations.InfinityCosmos.RepresentableEquivalence

open CategoryTheory Bicategory
open LeanFormalizations.InfinityCosmos.RepresentableEquivalence

universe u' v' w'

section
variable {B : Type u'} [Bicategory.{w',v'} B] {a b : B} (f : a ⟶ b)

example (h : ∀ X : B, (postcomp X f).IsEquivalence) :
    ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) :=
  (hasInverse_iff_postcomp_isEquivalence f).2 h

example (h : ∀ X : B, (postcomp X f).IsEquivalence) :
    ∃ e : Bicategory.Equivalence a b, e.hom = f :=
  (exists_adjointEquivalence_iff_postcomp f).2 h

example (h₀ : (postcomp b f).EssSurj) (h₁ : (postcomp a f).Full)
    (h₂ : (postcomp a f).Faithful) :
    ∃ g : b ⟶ a, Nonempty (𝟙 a ≅ f ≫ g) ∧ Nonempty (g ≫ f ≅ 𝟙 b) :=
  hasInverse_of_postcomp_tests f h₀ h₁ h₂

end

private def swapBool : Bool ≃ Bool where
  toFun := fun x => !x
  invFun := fun x => !x
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

private abbrev swapOrdinary := Discrete.equivalence swapBool
private abbrev Q := Cat.of (Discrete Bool)
private abbrev swap : Q ⟶ Q := swapOrdinary.functor.toCatHom

-- The actual equivalence moves the original false object to true.
example : (swap.toFunctor.obj (Discrete.mk false) : Discrete Bool).as = true := rfl

example (X : Cat.{0,0}) : (postcomp X swap).IsEquivalence :=
  postcomp_isEquivalence_of_inverse X
    (Cat.Hom.isoMk swapOrdinary.unitIso) (Cat.Hom.isoMk swapOrdinary.counitIso)

-- In contrast, selecting the initial object of [1] fails the actual
-- target representable test (the identity is not in the essential image).
private abbrev A := Cat.of (Fin 1)
private abbrev C := Cat.of (Fin 2)
private abbrev select0 : A ⟶ C :=
  ((Functor.const (Fin 1)).obj (0 : Fin 2)).toCatHom

example : ¬ (postcomp C select0).EssSurj := by
  intro h
  let g : C ⟶ A := (postcomp C select0).objPreimage (𝟙 C)
  let ε : g ≫ select0 ≅ 𝟙 C := (postcomp C select0).objObjPreimageIso (𝟙 C)
  have e : (1 : Fin 2) ⟶ (0 : Fin 2) := ε.inv.toNatTrans.app (1 : Fin 2)
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom e)
