module

import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev interval : SSet.{1} := Δ[1]

-- The nondegenerate edge still differs from the constant edge at the initial vertex.
example :
    (exInfinityUnit.app interval).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 interval)) ≠
      (exInfinityUnit.app interval).app (op ⦋1⦌)
        (SSet.yonedaEquiv (SSet.const (stdSimplex.obj₀Equiv.symm 0))) := by
  intro h
  have hm := (NatTrans.mono_iff_mono_app _).1 (mono_exInfinityUnit_app interval) (op ⦋1⦌)
  have h' := (mono_iff_injective _).1 hm h
  have hedge := SSet.yonedaEquiv.injective h'
  have hvertex := ConcreteCategory.congr_hom (NatTrans.congr_app hedge (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm 1)
  have hlabel := congrArg stdSimplex.obj₀Equiv hvertex
  change (1 : Fin 2) = 0 at hlabel
  exact (by decide : (1 : Fin 2) ≠ 0) hlabel

example (y : (exInfinity.obj interval) _⦋0⦌) :
    ∃! x : interval _⦋0⦌, (exInfinityUnit.app interval).app (op ⦋0⦌) x = y :=
  ((isIso_iff_bijective _).1 (isIso_exInfinityUnit_app_zero interval)).existsUnique y

end LeanFormalizations.Quasicategories
