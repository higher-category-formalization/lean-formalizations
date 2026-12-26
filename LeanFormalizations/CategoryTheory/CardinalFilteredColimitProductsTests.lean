module

import LeanFormalizations.CategoryTheory.CardinalFilteredColimitProducts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Filtered

open CategoryTheory ConcreteCategory Limits
open LeanFormalizations.CategoryTheory

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-! A coordinate is inhabited at and above its own stage in the filtration. -/
private def threshold (i : ℕ) : ℕ ⥤ Type where
  obj j := PLift (i ≤ j)
  map f := ↾fun x ↦ ⟨x.down.trans (leOfHom f)⟩
  map_id _ := by ext; subsingleton
  map_comp _ _ := by ext; subsingleton

private def thresholds {I : Type} (index : I → ℕ) : Discrete I ⥤ ℕ ⥤ Type :=
  Discrete.functor fun i ↦ threshold (index i)

private theorem nonempty_colimit_limit_thresholds {I : Type} (index : I → ℕ)
    [PreservesLimit (thresholds index) (colim : (ℕ ⥤ Type) ⥤ Type)] :
    Nonempty (colimit (limit (thresholds index))) := by
  let F := thresholds index
  let colimitFunctor : (ℕ ⥤ Type) ⥤ Type := colim
  let c := colimitFunctor.mapCone (limit.cone F)
  let s : (F ⋙ colimitFunctor).sections :=
    ⟨fun i ↦ colimit.ι (F.obj i) (index i.as) ⟨le_rfl⟩, by
      intro i j f
      have h : i = j := discreteEquiv.injective (Discrete.eq_of_hom f)
      subst j
      rw [show f = 𝟙 i from Subsingleton.elim _ _]
      exact congr_hom ((F ⋙ colimitFunctor).map_id i) _⟩
  let hc := isLimitOfPreserves colimitFunctor (limit.isLimit F)
  obtain ⟨x, _⟩ := ((Types.isLimit_iff_bijective_sectionOfCone c).1 ⟨hc⟩).surjective s
  exact ⟨x⟩

-- The coordinates at 0 and 1 have representatives at different first stages.
example : Nonempty (colimit (limit (thresholds (Fin.val : Fin 2 → ℕ)))) := by
  let : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  let := preservesLimitsOfShape_colim_types_of_isCardinalFiltered
    (J := ℕ) (κ := Cardinal.aleph0.{0})
    ((hasCardinalLT_aleph0_iff (Fin 2)).2 inferInstance)
  exact nonempty_colimit_limit_thresholds Fin.val

-- The empty product is the terminal simplicial set.
example : IsIso (terminalComparison (colim : (ℕ ⥤ SSet.{0}) ⥤ SSet.{0})) := by
  let : IsCardinalFiltered ℕ Cardinal.aleph0.{0} :=
    (isCardinalFiltered_aleph0_iff ℕ).2 inferInstance
  let := preservesLimitsOfShape_colim_sSet_of_isCardinalFiltered
    (J := ℕ) (κ := Cardinal.aleph0.{0})
    ((hasCardinalLT_aleph0_iff PEmpty).2 inferInstance)
  infer_instance

-- The countable product has a section after taking colimits coordinatewise.
-- At a given stage j its (j + 1)st coordinate is still empty.
example : ¬ PreservesLimit (thresholds (id : ℕ → ℕ)) (colim : (ℕ ⥤ Type) ⥤ Type) := by
  intro h
  obtain ⟨x⟩ := nonempty_colimit_limit_thresholds (id : ℕ → ℕ)
  obtain ⟨j, y, _⟩ := Types.jointly_surjective_of_isColimit
    (colimit.isColimit (limit (thresholds (id : ℕ → ℕ)))) x
  let z : PLift (j + 1 ≤ j) := (limit.π (thresholds id) ⟨j + 1⟩).app j y
  exact Nat.not_succ_le_self j z.down
