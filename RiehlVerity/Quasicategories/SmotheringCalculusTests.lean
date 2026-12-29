module

import RiehlVerity.Quasicategories.SmotheringCalculus
import Mathlib.CategoryTheory.SingleObj

/-!
# Cancellation with a non-full first factor

[The difference functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/SingleObj.lean#L139-L150)
by Yury Kudryashov (copyright 2019, Apache-2.0) sends an arrow x → y
to y x⁻¹. Every group element is hit, but fixing the endpoints gives
only one possible value. This tests footnote 2 of Elements 3.1.ii.
-/

open CategoryTheory Limits

universe u

namespace LeanFormalizations.SmotheringCalculusTests

open Quasicategories

noncomputable section

variable (G : Type u) [Group G]

private abbrev F : Codiscrete G ⥤ SingleObj G := SingleObj.differenceFunctor Codiscrete.as
private abbrev P : SingleObj G ⥤ Codiscrete Unit := (Functor.const _).obj ⟨()⟩

private theorem objects : Function.Surjective (F G).obj :=
  fun _ ↦ ⟨⟨1⟩, rfl⟩

private theorem arrows : Function.Surjective (F G).mapArrow.obj := by
  rintro ⟨x, y, k⟩
  refine ⟨Arrow.mk (Codiscrete.iso (Codiscrete.mk (1 : G)) (Codiscrete.mk (k : G))).hom, ?_⟩
  change Arrow.mk (X := SingleObj.star G) (Y := SingleObj.star G)
    ((k : G) * (1 : G)⁻¹) = _
  rw [inv_one, mul_one]
  rfl

private theorem not_full [Nontrivial G] : ¬ (F G).Full := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  obtain ⟨k, hk⟩ := (F G).map_surjective (X := ⟨1⟩) (Y := ⟨1⟩) x
  exact hx (hk.symm.trans (by change (1 : G) * 1⁻¹ = 1; simp))

private theorem composite : IsSmothering (F G ⋙ P G) := by
  refine ⟨fun _ ↦ ⟨⟨1⟩, rfl⟩, ⟨fun {x y} _ ↦ ⟨(Codiscrete.iso x y).hom, rfl⟩⟩, ⟨?_⟩⟩
  intro x y a _
  exact (Codiscrete.iso x y).isIso_hom

private theorem projection : IsSmothering (P G) :=
  (composite G).cancel_of_surjective (objects G) (arrows G)

private theorem strict_lift (f : Discrete Unit ⥤ Codiscrete G)
    (g : WalkingIso.{0} ⥤ Codiscrete Unit) :
    ∃ l : WalkingIso.{0} ⥤ Codiscrete G,
      (Functor.const (Discrete Unit)).obj WalkingIso.zero ⋙ l = f ∧
      l ⋙ F G ⋙ P G = g :=
  (composite G).lift_walkingIso f g (Discrete.functor_ext fun _ ↦ rfl)

end

end LeanFormalizations.SmotheringCalculusTests
