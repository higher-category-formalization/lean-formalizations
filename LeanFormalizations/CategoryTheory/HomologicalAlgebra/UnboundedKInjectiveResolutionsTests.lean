module

import LeanFormalizations.CategoryTheory.HomologicalAlgebra.UnboundedKInjectiveResolutions
import Mathlib.Algebra.Category.Grp.AB

open CategoryTheory
open LeanFormalizations.HomologicalAlgebra

universe u

-- Functorial replacement on abelian groups distinguishes any two
-- cochain maps that were distinct before replacement.
example {K L : CochainComplex (AddCommGrpCat.{u}) ℤ}
    (f g : K ⟶ L) (hne : f ≠ g) :
    ∃ (R : _ ⥤ _) (η : 𝟭 _ ⟶ R),
      Mono (η.app K) ∧ QuasiIso (η.app K) ∧ (R.obj K).IsKInjective ∧
      (∀ n, Injective ((R.obj K).X n)) ∧ R.map f ≠ R.map g := by
  obtain ⟨R, η, hR⟩ := exists_functorial_kInjective_replacement
    (C := AddCommGrpCat.{u})
  obtain ⟨hm, hq, hK, hterms⟩ := hR K
  have : Mono (η.app L) := (hR L).1
  refine ⟨R, η, hm, hq, hK, hterms, fun he ↦ hne ?_⟩
  apply (cancel_mono (η.app L)).mp
  change (𝟭 _).map f ≫ η.app L = (𝟭 _).map g ≫ η.app L
  rw [η.naturality, η.naturality, he]

-- Resolve the exact client interface through the single Shared entry module.
example {C : Type u} [Category C] [Abelian C] [IsGrothendieckAbelian.{u} C] :
    HasKInjectiveResolutions C :=
  hasKInjectiveResolutions_of_grothendieckAbelian
