module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.AcyclicQuotientStep
public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.ExactColimitHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Monomorphisms
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

import Mathlib.Algebra.Homology.HomologicalComplexLimits

public section

open CategoryTheory Limits HomologicalComplex MorphismProperty

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- The monomorphic quasi-isomorphisms on actual unbounded cochain complexes. -/
def acyclicMonomorphisms : MorphismProperty (CochainComplex C ℤ) :=
  monomorphisms _ ⊓ quasiIso C (.up ℤ)

theorem acyclicMonomorphisms_iff {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    acyclicMonomorphisms C f ↔ Mono f ∧ QuasiIso f := Iff.rfl

instance : (acyclicMonomorphisms C).RespectsIso :=
  inferInstanceAs ((monomorphisms _ ⊓ quasiIso C (.up ℤ)).RespectsIso)

instance : (acyclicMonomorphisms C).IsMultiplicative :=
  inferInstanceAs ((monomorphisms _ ⊓ quasiIso C (.up ℤ)).IsMultiplicative)

instance : (acyclicMonomorphisms C).IsStableUnderRetracts :=
  inferInstanceAs ((monomorphisms _ ⊓ quasiIso C (.up ℤ)).IsStableUnderRetracts)

instance : (acyclicMonomorphisms C).IsStableUnderCobaseChange where
  of_isPushout sq h := ⟨(monomorphisms _).of_isPushout sq h.1,
    letI : Mono _ := h.1
    quasiIso_of_isPushout sq.flip h.2⟩

set_option backward.defeqAttrib.useBackward true in
private theorem cochainShortComplex_preservesColimits (J : Type*) [Category J]
    [HasColimitsOfShape J C] (n : ℤ) :
    PreservesColimitsOfShape J (shortComplexFunctor C (.up ℤ) n) where
  preservesColimit :=
    { preserves := fun hc ↦ ⟨ShortComplex.isColimitOfIsColimitπ _
        (isColimitOfPreserves (eval C (.up ℤ) ((ComplexShape.up ℤ).prev n)) hc)
        (isColimitOfPreserves (eval C (.up ℤ) n) hc)
        (isColimitOfPreserves (eval C (.up ℤ) ((ComplexShape.up ℤ).next n)) hc)⟩ }

theorem acyclicMonomorphisms_stable_exactColimits
    (J : Type*) [Category J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] :
    (acyclicMonomorphisms C).IsStableUnderColimitsOfShape J where
  condition F₁ F₂ c₁ c₂ h₁ h₂ f hf φ hφ := by
    have hm (j : J) : Mono (f.app j) := (hf j).1
    have : Mono f := NatTrans.mono_of_mono_app f
    refine ⟨colim.map_mono' f h₁ h₂ φ hφ, ?_⟩
    change QuasiIso φ
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    let H := homologyFunctor C (.up ℤ) n
    have := shortComplexHomology_preservesExactColimits C J
    have := cochainShortComplex_preservesColimits C J n
    have : PreservesColimitsOfShape J H :=
      inferInstanceAs (PreservesColimitsOfShape J
        (shortComplexFunctor C (.up ℤ) n ⋙ ShortComplex.homologyFunctor C))
    refine (IsStableUnderColimitsOfShape.isomorphisms C J).condition
      (F₁ ⋙ H) (F₂ ⋙ H) (H.mapCocone c₁) (H.mapCocone c₂)
      (isColimitOfPreserves H h₁) (isColimitOfPreserves H h₂)
      (Functor.whiskerRight f H) (fun j ↦ ?_) (H.map φ) (fun j ↦ ?_)
    · have : QuasiIso (f.app j) := (hf j).2
      exact inferInstanceAs (IsIso (homologyMap (f.app j) n))
    · simpa only [Functor.mapCocone_ι_app, Functor.whiskerRight_app, ← Functor.map_comp]
        using H.congr_map (hφ j)

variable [IsGrothendieckAbelian.{w} C]

instance : (acyclicMonomorphisms C).IsStableUnderFilteredColimits.{w, w} where
  isStableUnderColimitsOfShape J := acyclicMonomorphisms_stable_exactColimits C J

instance : (acyclicMonomorphisms C).IsStableUnderCoproducts.{w} where
  isStableUnderCoproductsOfShape J := acyclicMonomorphisms_stable_exactColimits C (Discrete J)

#print axioms acyclicMonomorphisms_stable_exactColimits

end LeanFormalizations.HomologicalAlgebra
