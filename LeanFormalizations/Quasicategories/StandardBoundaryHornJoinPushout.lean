module

public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
public import LeanFormalizations.Quasicategories.StandardBoundaryHornJoin
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# The standard boundary–horn join pushout

The shifted horn is the actual pushout of the joined boundary and joined
horn over their common join. For a left horn the inclusion into the
ambient join is inner anodyne, as in the dual of HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The join of the left boundary with the full right simplex maps into
the shifted horn through the standard join comparison. -/
noncomputable def standardBoundaryJoinToHorn {m n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (∂Δ[m + 1] : SSet.{u}) Δ[n + 1] ⟶
      Λ[m + n + 3, standardBoundaryHornJoinIndex (m := m) i] :=
  (SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i)).lift
    (simplicialJoinBifunctor.map ((SSet.boundary (m + 1)).ι ×ₘ 𝟙 Δ[n + 1]) ≫
      (standardBoundaryHornJoinIso m n).hom)
    (standardBoundaryHornJoin_range_sup i ▸ le_sup_left)

/-- The join of the full left simplex with the right horn maps into the
shifted horn through the standard join comparison. -/
noncomputable def standardHornJoinToHorn {m n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (Δ[m + 1] : SSet.{u}) Λ[n + 1, i] ⟶
      Λ[m + n + 3, standardBoundaryHornJoinIndex (m := m) i] :=
  (SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i)).lift
    (simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ (SSet.horn (n + 1) i).ι) ≫
      (standardBoundaryHornJoinIso m n).hom)
    (standardBoundaryHornJoin_range_sup i ▸ le_sup_right)

/-- The boundary arm has the actual ambient joined inclusion. -/
theorem standardBoundaryJoinToHorn_comp_inclusion {m n : ℕ} (i : Fin (n + 2)) :
    standardBoundaryJoinToHorn.{u} (m := m) i ≫
      (SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i)).ι =
    simplicialJoinBifunctor.map ((SSet.boundary (m + 1)).ι ×ₘ 𝟙 Δ[n + 1]) ≫
      (standardBoundaryHornJoinIso m n).hom :=
  SSet.Subcomplex.lift_ι _ _

/-- The horn arm has the actual ambient joined inclusion. -/
theorem standardHornJoinToHorn_comp_inclusion {m n : ℕ} (i : Fin (n + 2)) :
    standardHornJoinToHorn.{u} (m := m) i ≫
      (SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i)).ι =
    simplicialJoinBifunctor.map (𝟙 Δ[m + 1] ×ₘ (SSet.horn (n + 1) i).ι) ≫
      (standardBoundaryHornJoinIso m n).hom :=
  SSet.Subcomplex.lift_ι _ _

/-- The shifted horn is the pushout of the actual joined boundary and joined
horn over the common join of boundary and horn. -/
theorem standardBoundaryHornJoin_isPushout {m n : ℕ} (i : Fin (n + 2)) :
    IsPushout
      (simplicialJoinBifunctor.map (𝟙 (∂Δ[m + 1] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι))
      (simplicialJoinBifunctor.map ((SSet.boundary (m + 1)).ι ×ₘ 𝟙 (Λ[n + 1, i] : SSet.{u})))
      (standardBoundaryJoinToHorn i) (standardHornJoinToHorn i) :=
  simplicialJoin_subcomplex_isPushout_comp_iso (SSet.boundary (m + 1)) (SSet.horn (n + 1) i)
    (standardBoundaryHornJoinIso m n) (standardBoundaryHornJoin_range_sup i)

/-- For a left horn, the map from the shifted pushout horn to the full join
is inner anodyne. -/
theorem standardBoundaryHornJoin_innerAnodyne {m n : ℕ} (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1)) :
    SSet.innerAnodyneExtensions.{u}
      ((SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i)).ι ≫
        (standardBoundaryHornJoinIso m n).inv) := by
  rw [SSet.innerAnodyneExtensions.cancel_right_of_respectsIso]
  apply SSet.innerAnodyneExtensions.horn_ι
  · change 0 < (standardBoundaryHornJoinIndex (m := m) i).val
    rw [standardBoundaryHornJoinIndex_val]
    omega
  · change (standardBoundaryHornJoinIndex (m := m) i).val < m + n + 3
    rw [standardBoundaryHornJoinIndex_val]
    have hi' : i.val < n + 1 := hi
    omega

end LeanFormalizations.Quasicategories
