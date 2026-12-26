/-
Copyright (c) 2026 The Lean Formalizations contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Lean Formalizations contributors
-/
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickeningUniverse

open CategoryTheory EnrichedCategory Opposite Simplicial
open CategoryTheory.SimplicialThickening

private def fullPath : Path (ULift.up.{0} (0 : Fin 3)) (ULift.up.{0} (2 : Fin 3)) :=
  Path.Icc (by decide)

-- The interval path from 0 to 2 retains its interior vertex at the higher universe.
example :
    ULift.up.{1} (1 : Fin 3) ∈
      ((((uliftOrdinalHomIso.{0, 1} 2 0 2).hom.app (op ⦋0⦌))
        ⟨ComposableArrows.mk₀ fullPath⟩).obj 0).I := by
  erw [uliftOrdinalHomIso_hom_app_obj_I.{0, 1} 2 0 2 (op ⦋0⦌)
    ⟨ComposableArrows.mk₀ fullPath⟩ 0]
  refine ⟨ULift.up.{0} (1 : Fin 3), ?_, rfl⟩
  change (0 : Fin 3) ≤ 1 ∧ (1 : Fin 3) ≤ 2
  decide

-- The actual ordinal operator identifying 0 and 1 commutes with the lift.
private abbrev collapse : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0

example : collapse.toOrderHom 0 = collapse.toOrderHom 1 := by decide

example :
    (SSet.uliftFunctor.{1, 0}).map
      ((functor collapse.toOrderHom.uliftMap).map
        ⟨ULift.up.{0} (0 : Fin 3)⟩ ⟨ULift.up.{0} (2 : Fin 3)⟩) ≫
        (uliftOrdinalHomIso.{0, 1} 1 0 1).hom =
      (uliftOrdinalHomIso.{0, 1} 2 0 2).hom ≫
        (functor collapse.toOrderHom.uliftMap).map
          ⟨ULift.up.{1} (0 : Fin 3)⟩ ⟨ULift.up.{1} (2 : Fin 3)⟩ :=
  uliftOrdinalHomIso_naturality collapse 0 2

-- The isomorphism for reverse endpoints has no path to act on.
example :
    IsEmpty (((⟨ULift.up.{1} (2 : Fin 3)⟩ : SimplicialThickening _) ⟶[SSet.{1}]
      ⟨ULift.up.{1} (0 : Fin 3)⟩).obj (op ⦋0⦌)) :=
  ⟨fun a ↦ (by decide : ¬ ULift.up.{1} (2 : Fin 3) ≤ ULift.up.{1} (0 : Fin 3))
    (Path.le (a.obj 0))⟩
