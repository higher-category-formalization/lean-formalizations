module

import RiehlVerity.InfinityCosmos.StrictSliceReflection
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
A strict example in Cat uses Mathlib's [codiscrete category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/CodiscreteCategory.lean)
by Alvaro Belmonte and Joël Riou (copyright (c) 2024 Alvaro Belmonte)
and [Cat](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat.lean#L156-L173)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under MIT OR Apache-2.0.
-/

open CategoryTheory Bicategory

universe v u

namespace LeanFormalizations.StrictSliceReflectionTests

open InfinityCosmos HomotopyTwoCategory

noncomputable section

-- Apply the theorem using the mounted lifting result on homotopy 2-categories.
theorem homotopy {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (B : C) {X Y : IsofibrationSlice K B} (f : X ⟶ Y) :
    (∃ e : Bicategory.Equivalence X Y, e.hom = f) ↔
      ∃ e : Bicategory.Equivalence X.left Y.left, e.hom = f.left :=
  StrictSlice.equivalence_iff f (fun g α ↦
    exists_liftIso_of_isofibration K (p := X.hom) X.prop (u := g) α)

-- Over the identity projection a nonidentity constant inverse cannot
-- itself lie over the base. The lifted inverse has to move.
theorem moving :
    let B := Cat.of (Codiscrete Bool)
    let X : StrictSlice (⊤ : MorphismProperty Cat.{0, 0}) B := StrictSlice.mk (𝟙 B) trivial
    let g : B ⟶ B := (Codiscrete.functor (fun _ : Codiscrete Bool ↦ false)).toCatHom
    ∃ e : Bicategory.Equivalence X X, e.hom = 𝟙 X ∧
      Nonempty (g ≅ e.inv.left) ∧ g ≠ e.inv.left := by
  intro B X g
  have h : 𝟙 B ≅ g :=
    Cat.Hom.isoMk (Codiscrete.natIso (F := 𝟭 (Codiscrete Bool))
      (G := Codiscrete.functor (fun _ : Codiscrete Bool ↦ false)))
  have η : 𝟙 X.left ≅ (𝟙 X : X ⟶ X).left ≫ g :=
    h ≪≫ (λ_ g).symm
  have ε : g ≫ (𝟙 X : X ⟶ X).left ≅ 𝟙 X.left :=
    (ρ_ g) ≪≫ h.symm
  obtain ⟨e, he, hi⟩ := StrictSlice.reflectsEquivalence (𝟙 X) (g := g) (by
    intro a α
    refine ⟨𝟙 B, Strict.id_comp _, (ρ_ a).symm ≪≫ α, ?_⟩
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext
    exact Subsingleton.elim (α := Unit) _ _) η ε
  refine ⟨e, he, hi, ?_⟩
  intro hg
  have hg' : g ≫ 𝟙 B = 𝟙 B := hg ▸ StrictSlice.triangle e.inv
  exact Bool.false_ne_true (congrArg (fun f : B ⟶ B ↦
    Codiscrete.as (f.toFunctor.obj (Codiscrete.mk true))) hg')

end

end LeanFormalizations.StrictSliceReflectionTests
