module

import LeanFormalizations

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

-- No quasicategory assumption is available on this indexing horn.
example (x : (Λ[2, (1 : Fin 3)] : SSet.{0}) _⦋0⦌) :
    rightAnodyneExtensions (SSet.const (X := (Δ[0] : SSet.{0})) (pointOvercategoryIdentity x)) :=
  rightAnodyneExtensions_pointOvercategoryIdentity x

end LeanFormalizations.Quasicategories
