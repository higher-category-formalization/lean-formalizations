module

public import LeanFormalizations.Quasicategories.HomotopyPullbackComparison
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.IsConnected

/-!
# Strict fibers of smothering functors

For a smothering functor, surjectivity on objects gives a point in each strict fiber.
Fullness lifts the base identity to a morphism between any two specified fiber objects.
Reflection of isomorphisms makes every fiber morphism invertible, with inverse again over
the same identity.
[Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.1.3](https://math.jhu.edu/~eriehl/elements.pdf#page=79).

The proof uses the following Mathlib APIs at
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

- Strict fibers and their morphism extensionality are by Calle Sönne and Paul Lezeau
  (copyright (c) 2024 Calle Sönne).
  [Strict fiber and its category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/FiberedCategory/Fiber.lean#L35-L58),
  [fiber object constructor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/FiberedCategory/Fiber.lean#L77-L78).
- Morphism lifts, including inversion of a lift of an identity, are by Paul Lezeau and Calle Sönne
  (copyright (c) 2024 Calle Sönne).
  [Transport of a lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/FiberedCategory/HomLift.lean#L89-L109),
  [inverse of a lift of an identity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/FiberedCategory/HomLift.lean#L281-L283).
- Surjectivity of the morphism map of a full functor is by Kim Morrison
  (copyright (c) 2018 Kim Morrison).
  [Full functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L42-L45).
- Equality morphisms are by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).
  [Equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L46),
  [invertibility of equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L236-L238).
- Reflection of isomorphisms is by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta).
  [Reflection of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/ReflectsIso/Basic.lean#L32-L38).
- The isomorphism APIs are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
  (copyright (c) 2017 Kim Morrison). The groupoid API is by Reid Barton, Kim Morrison and
  David Wärn (copyright (c) 2018 Reid Barton).
  [Isomorphisms and inverses](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L233-L277),
  [groupoid predicate](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Groupoid.lean#L118-L122).
- Connectivity by zigzags is by Bhavik Mehta and Jakob von Raumer
  (copyright (c) 2020 Bhavik Mehta).
  [Zigzag of a morphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/IsConnected.lean#L342-L343),
  [connectivity by zigzags](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/IsConnected.lean#L435-L438).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory

universe u v w t

namespace LeanFormalizations.Quasicategories.IsSmothering

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{t} D] {F : C ⥤ D}

/-- A strict fiber of a smothering functor is nonempty. -/
theorem fiber_nonempty (hF : IsSmothering F) (b : D) : Nonempty (F.Fiber b) := by
  obtain ⟨x, hx⟩ := hF.surjective b
  exact ⟨Functor.Fiber.mk hx⟩

/-- Every morphism of the strict fiber of a smothering functor is invertible in that fiber. -/
theorem fiber_isGroupoid (hF : IsSmothering F) (b : D) : IsGroupoid (F.Fiber b) where
  all_isIso {x y} f := by
    have : F.IsHomLift (𝟙 b) f.1 := f.2
    have : IsIso (F.map f.1) := by
      rw [IsHomLift.fac' F (𝟙 b) f.1]
      infer_instance
    have : IsIso f.1 := hF.reflectsIsomorphisms.reflects f.1
    let g : y ⟶ x := ⟨inv f.1, IsHomLift.lift_id_inv_isIso F b f.1⟩
    refine ⟨g, ?_, ?_⟩
    · exact Functor.Fiber.hom_ext (IsIso.hom_inv_id f.1)
    · exact Functor.Fiber.hom_ext (IsIso.inv_hom_id f.1)

/-- Any two specified objects of a strict fiber of a smothering functor are isomorphic. -/
theorem fiber_nonempty_iso (hF : IsSmothering F) {b : D} (x y : F.Fiber b) :
    Nonempty (x ≅ y) := by
  have : IsGroupoid (F.Fiber b) := hF.fiber_isGroupoid b
  obtain ⟨f, hf⟩ := hF.full.map_surjective (eqToHom x.2 ≫ 𝟙 b ≫ eqToHom y.2.symm)
  let g : x ⟶ y := ⟨f, IsHomLift.of_fac' F (𝟙 b) f x.2 y.2 hf⟩
  exact ⟨asIso g⟩

/-- A strict fiber of a smothering functor is connected. -/
theorem fiber_isConnected (hF : IsSmothering F) (b : D) : IsConnected (F.Fiber b) := by
  have : Nonempty (F.Fiber b) := hF.fiber_nonempty b
  apply zigzag_isConnected
  intro x y
  obtain ⟨e⟩ := hF.fiber_nonempty_iso x y
  exact Zigzag.of_hom e.hom

end LeanFormalizations.Quasicategories.IsSmothering
