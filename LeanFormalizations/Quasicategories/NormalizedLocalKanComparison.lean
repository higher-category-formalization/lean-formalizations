module

public import LeanFormalizations.Quasicategories.StrictCellInduction
public import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Local Kan data for a comparison over a common target

For a factorization over a fixed locally Kan simplicial category, the two
homwise fibrations imply that the upper homs are Kan. Invertibility of the
original upper hom maps in the Kan homotopy category therefore gives actual
simplicial homotopy inverses. The lower hom comparison is the identity
transported along the two endpoint equalities of the given square.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

variable {C C' D : SCat.{u}} {p : C ⟶ D} {p' : C' ⟶ D} {u₀ : C ⟶ C'}
  (w : CommSq p u₀ (𝟙 D) p')

set_option backward.isDefEq.respectTransparency false in
/-- The actual lower hom map over a common target is an isomorphism,
including when its endpoints are identified by nondefinitional equalities. -/
theorem targetHomMap_isIso_of_id (x y : C) : IsIso (targetHomMap w x y) := by
  rw [targetHomMap, homMap]
  change IsIso (𝟙 (p.obj x ⟶[SSet] p.obj y) ≫ eqToHom _)
  infer_instance

namespace RelativeBoundaryDiagram

/-- Assemble the homwise data of the strict extension comparison over a
common locally Kan target directly from the given hom fibrations and
invertibility of the original upper hom maps in the Kan homotopy category. -/
theorem localKanComparison_of_normalized
    (hD : ∀ x y : D, (x ⟶[SSet] y).KanComplex)
    (hp : ∀ x y : C, Fibration (p.map x y))
    (hp' : ∀ x y : C', Fibration (p'.map x y))
    (hu : ∀ x y : C, IsIso (toKanHomotopyCategory.map (u₀.map x y))) :
    LocalKanComparison w := by
  have hC (x y : C) : (x ⟶[SSet] y).KanComplex := by
    let _ := hD (p.obj x) (p.obj y)
    let _ := hp x y
    exact isFibrant_of_fibration (p.map x y)
  have hC' (x y : C') : (x ⟶[SSet] y).KanComplex := by
    let _ := hD (p'.obj x) (p'.obj y)
    let _ := hp' x y
    exact isFibrant_of_fibration (p'.map x y)
  refine ⟨hC, hD, hC', hD, hp, hp', ?_, ?_⟩
  · intro x y
    let _ := hC x y
    let _ := hC' (u₀.obj x) (u₀.obj y)
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan (u₀.map x y)).1 (hu x y)
  · intro x y
    let _ := targetHomMap_isIso_of_id w x y
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)

end RelativeBoundaryDiagram
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
