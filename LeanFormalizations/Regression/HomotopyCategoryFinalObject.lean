import LeanFormalizations

open CategoryTheory Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev I : SSet.{0} := Δ[1]
private abbrev first : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev last : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

local instance : I.Quasicategory :=
  (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory

private def forward : I.Edge first last :=
  Edge.mk (stdSimplex.edge 1 0 1 (by decide))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

noncomputable example : IsTerminal (SSet.HomotopyCategory.mk last) :=
  isTerminal_homotopyCategory_mk_of_rightAnodyne last
    (IsFinal.rightAnodyneExtensions_point isFinal_stdSimplexOne_one)

example (f : SSet.HomotopyCategory.mk first ⟶ SSet.HomotopyCategory.mk last) :
    f = SSet.HomotopyCategory.homMk forward :=
  (IsFinal.isTerminal_homotopyCategory_mk isFinal_stdSimplexOne_one).hom_ext _ _

end LeanFormalizations.Quasicategories
