module

public import LeanFormalizations.CompleteSegalSpaces.Segal
public import LeanFormalizations.Quasicategories.Isofibrations

/-!
# Complete Segal spaces

We use Riehl–Verity, *Elements of ∞-Category Theory* (2022), Definition E.2.1.
The Segal predicate uses the inner-horn formulation. Completeness is the
trivial Kan fibration condition on restriction from the coherent isomorphism
to its source vertex. The target weighted limit is the object space by
simplicial Yoneda.

For the comparison with the spine formulation, see Joyal–Tierney,
*Quasi-categories vs Segal spaces*, 3.4.
-/

@[expose] public section

open CategoryTheory

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- A bisimplicial set, regarded as a simplicial object in simplicial sets.
The outer simplicial direction is horizontal. -/
abbrev BisimplicialSet := SimplicialObject SSet.{u}

/-- The Segal condition on a Reedy-fibrant simplicial space, formulated with inner horns. -/
abbrev IsSegalSpaceSpec := IsSegalSpace.{u}

/-- Rezk completeness asks that restriction from the coherent isomorphism to its
source define a trivial Kan fibration of vertical simplicial sets. -/
def IsRezkComplete (X : BisimplicialSet.{u}) : Prop :=
  SSet.modelCategoryQuillen.I.rlp (horizontalRestriction X SSet.coherentIso.sourceInclusion)

/-- A complete Segal space satisfies the Segal and Rezk completeness conditions. -/
def IsCompleteSegalSpaceSpec (X : BisimplicialSet.{u}) : Prop :=
  IsSegalSpaceSpec X ∧ IsRezkComplete X

/-- The full subcategory of complete Segal spaces among simplicial spaces. -/
abbrev CompleteSegalSpace := ObjectProperty.FullSubcategory IsCompleteSegalSpaceSpec.{u}

end LeanFormalizations.CompleteSegalSpaces
