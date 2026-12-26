module

import LeanFormalizations.Quasicategories.EnrichedEquivalence
import Mathlib.CategoryTheory.SingleObj

/-! Ordinary-import stock reuse for Riehl–Verity Definition A.3.15.
The isomorphisms must be on the actual enriched hom objects, not merely
the underlying ordinary hom sets. -/

open CategoryTheory MonoidalCategory EnrichedCategory

namespace LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests

section Generic

universe w v u t

variable (V : Type w) [Category.{v} V] [MonoidalCategory V]
  (C : Type u) [EnrichedCategory V C] (D : Type t) [EnrichedCategory V D]

/-- The literal definition for a pair of enriched categories, using
the existing whole-hom enriched equivalence criterion. -/
example :
    (∃ F : EnrichedFunctor V C D,
      (∀ x y : C, IsIso (F.map x y)) ∧
      (∀ d : ForgetEnrichment V D,
        ∃ c : ForgetEnrichment V C, Nonempty (F.forget.obj c ≅ d))) ↔
      ∃ F : EnrichedFunctor V C D, IsEquivalence F := by
  constructor
  · rintro ⟨F, h, s⟩
    exact ⟨F, (isEquivalence_iff F).mpr ⟨h, ⟨s⟩⟩⟩
  · rintro ⟨F, h⟩
    obtain ⟨hf, hs⟩ := (isEquivalence_iff F).mp h
    refine ⟨F, hf, ?_⟩
    intro d
    exact @Functor.EssSurj.mem_essImage _ _ _ _ F.forget hs d

variable (F : EnrichedFunctor V C D)

example : IsEquivalence F ↔
    (∀ x y : C, IsIso (F.map x y)) ∧ F.forget.EssSurj :=
  isEquivalence_iff F

noncomputable example (h : IsEquivalence F) (x y : C) :
    (x ⟶[V] y) ≅ (F.obj x ⟶[V] F.obj y) :=
  homIso F ((isEquivalence_iff F).mp h).1 x y

example (h : IsEquivalence F) (x y : C) :
    (homIso F ((isEquivalence_iff F).mp h).1 x y).hom = F.map x y :=
  rfl

example (h : IsEquivalence F) : F.forget.IsEquivalence :=
  IsEquivalence.forget h

end Generic

namespace Moving

/-! Enrich a genuinely nontrivial ordinary one-object category over Type.
Swapping the two natural-number labels is an isomorphism of every entire
hom object, while erasing them is not, despite identical object actions. -/

private abbrev S := SingleObj (ℕ × ℕ)

local instance : EnrichedCategory (Type) S := enrichedCategoryTypeOfCategory S

private def swapEquiv : (ℕ × ℕ) ≃ (ℕ × ℕ) where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private def swap : EnrichedFunctor (Type) S S where
  obj x := x
  map _ _ := TypeCat.ofHom Prod.swap
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  map_comp _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private def erase : EnrichedFunctor (Type) S S where
  obj x := x
  map _ _ := TypeCat.ofHom (fun _ => (1, 1))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  map_comp _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private abbrev star : S := SingleObj.star (ℕ × ℕ)

theorem actualSwapHom : swap.map star star (2, 3) = (3, 2) := rfl

theorem swapNotIdentity : swap.map star star ≠ 𝟙 (star ⟶[Type] star) := by
  intro h
  have hh : ((3, 2) : ℕ × ℕ) = (2, 3) :=
    congrArg (fun k : (star ⟶[Type] star) ⟶ (star ⟶[Type] star) => k (2, 3)) h
  exact (by decide : ((3, 2) : ℕ × ℕ) ≠ (2, 3)) hh

theorem swapFullyFaithful : FullyFaithful swap := by
  intro x y
  change IsIso (TypeCat.ofHom (Prod.swap : (ℕ × ℕ) → (ℕ × ℕ)))
  exact swapEquiv.toIso.isIso_hom

theorem swapEssSurj : swap.forget.EssSurj :=
  Functor.essSurj_of_surj (fun d => ⟨d, rfl⟩)

theorem swapIsEquivalence : IsEquivalence swap :=
  (isEquivalence_iff swap).mpr ⟨swapFullyFaithful, swapEssSurj⟩

theorem actualInverseHom :
    (homIso swap swapFullyFaithful star star).inv (3, 2) = (2, 3) := by
  apply ((isIso_iff_bijective (swap.map star star)).mp
    (swapFullyFaithful star star)).1
  change (homIso swap swapFullyFaithful star star).hom
      ((homIso swap swapFullyFaithful star star).inv (3, 2)) = (3, 2)
  exact congrArg (fun k : (star ⟶[Type] star) ⟶ (star ⟶[Type] star) => k (3, 2))
    (homIso swap swapFullyFaithful star star).inv_hom_id

theorem eraseEssSurj : erase.forget.EssSurj :=
  Functor.essSurj_of_surj (fun d => ⟨d, rfl⟩)

theorem eraseNotFullyFaithful : ¬ FullyFaithful erase := by
  intro h
  have hi := ((isIso_iff_bijective (erase.map star star)).mp (h star star)).1
  have he : ((2, 3) : ℕ × ℕ) = (3, 2) := hi (by rfl)
  exact (by decide : ((2, 3) : ℕ × ℕ) ≠ (3, 2)) he

theorem eraseNotEquivalence : ¬ IsEquivalence erase :=
  fun h => eraseNotFullyFaithful ((isEquivalence_iff erase).mp h).1

end Moving

end LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests

#print axioms LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests.Moving.actualSwapHom
#print axioms LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests.Moving.swapNotIdentity
#print axioms LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests.Moving.swapFullyFaithful
#print axioms LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests.Moving.swapIsEquivalence
#print axioms LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests.Moving.actualInverseHom
#print axioms LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests.Moving.eraseEssSurj
#print axioms LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests.Moving.eraseNotFullyFaithful
#print axioms LeanFormalizations.Quasicategories.EnrichedEquivalence.A315Tests.Moving.eraseNotEquivalence
