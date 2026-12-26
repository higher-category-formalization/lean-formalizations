module

import LeanFormalizations.Quasicategories.JoinCartesianSquare

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories.Cisinski3416

open LeanFormalizations.Quasicategories

example {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] :
    Mono (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)) ∧
      Mono (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)) ∧
      Mono (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)) ∧
      Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) := by
  exact joinSquare_monos k j

example {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] :
    IsPullback (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y))
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) := by
  exact joinSquare_isPullback k j

example {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] :
    let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)
    let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ j)
    let Q := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
    IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
      (Q.lift a le_sup_left) (Q.lift b le_sup_right) := by
  exact joinSquare_union_isPushout k j

example {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] :
    Mono (pushout.desc (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y))
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ j))
      (joinSquare_isPullback k j).w) := by
  exact joinSquare_pushout_desc_mono k j

-- Nonempty, distinct endpoint faces in both factors.
example :
    let A : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {0}
    let B : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {1}
    IsPullback (simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet)))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Δ[1]))
      (simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ B.ι)) := by
  dsimp only
  exact joinSquare_isPullback _ _

-- Empty subcomplex in the first factor, proper face in the second.
example :
    let A : (Δ[1] : SSet.{u}).Subcomplex := ⊥
    let B : (Δ[2] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {0, 2}
    IsPullback (simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet)))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Δ[2]))
      (simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ B.ι)) := by
  dsimp only
  exact joinSquare_isPullback _ _

-- The actual union maps for different proper face inclusions.
example :
    let A : (Δ[2] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {0, 2}
    let B : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {1}
    let a := simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Δ[1])
    let b := simplicialJoinBifunctor.map (𝟙 Δ[2] ×ₘ B.ι)
    let Q := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
    IsPushout (simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet)))
      (Q.lift a le_sup_left) (Q.lift b le_sup_right) := by
  dsimp only
  exact joinSquare_union_isPushout _ _

end LeanFormalizations.Quasicategories.Cisinski3416
