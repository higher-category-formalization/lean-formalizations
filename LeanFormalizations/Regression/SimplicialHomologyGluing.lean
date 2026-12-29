import LeanFormalizations

/-!
# Root export coverage for simplicial homology pushout gluing

Checks that importing `LeanFormalizations` exposes the public simplicial homology gluing
declarations and their concrete `ModuleCat` specializations.
-/

open CategoryTheory Limits
open LeanFormalizations.Topology.SimplicialHomologyGluing

namespace LeanFormalizations.Regression.SimplicialHomologyGluing

example : List Lean.Name :=
  [``isPushout_chainComplexMap_of_isPushout,
   ``quasiIso_chainComplexMap_of_isPushout_map,
   ``quasiIso_chainComplexMap_pushoutMap,
   ``chainComplexMap_pushoutMap_eq_desc,
   ``quasiIso_chainComplexMap_of_isPushout_map_module,
   ``quasiIso_chainComplexMap_pushoutMap_module]

example {A₁ A₁' B₁ A₂ A₂' B₂ : SSet.{0}}
    {f₁ : A₁ ⟶ A₁'} {g₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ A₂'} {g₂ : A₂ ⟶ B₂}
    [Mono f₁] [Mono f₂]
    {α : A₁ ⟶ A₂} {α' : A₁' ⟶ A₂'} {β : B₁ ⟶ B₂}
    (hg : g₁ ≫ β = α ≫ g₂) (hf : f₁ ≫ α' = α ≫ f₂)
    [QuasiIso (SSet.chainComplexMap α (ModuleCat.of ℤ ℤ))]
    [QuasiIso (SSet.chainComplexMap α' (ModuleCat.of ℤ ℤ))]
    [QuasiIso (SSet.chainComplexMap β (ModuleCat.of ℤ ℤ))] :
    QuasiIso (SSet.chainComplexMap (pushout.map g₁ f₁ g₂ f₂ β α' α hg hf) (ModuleCat.of ℤ ℤ)) :=
  quasiIso_chainComplexMap_pushoutMap_module (ModuleCat.of ℤ ℤ) hg hf

end LeanFormalizations.Regression.SimplicialHomologyGluing
