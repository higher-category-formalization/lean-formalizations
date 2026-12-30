module

import LeanFormalizations.Quasicategories.JoinCartesianSquare
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

open CategoryTheory Limits Opposite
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

private theorem omittedVertex (i : Fin 2) (d : AugmentedSimplexCategoryᵒᵖ)
    (hd : d = op (.of ⦋0⦌)) :
    ∃ x, x ∉ Set.range ((terminalAugmentation.{u}.map (SSet.stdSimplex.δ i)).app d) := by
  subst d
  change ∃ x : (Δ[1] : SSet.{u}) _⦋0⦌, x ∉ Set.range ((SSet.stdSimplex.δ i).app _)
  refine ⟨SSet.stdSimplex.const 1 i _, ?_⟩
  rintro ⟨v, hv⟩
  have h := congrArg (fun z ↦ SSet.stdSimplex.asOrderHom z 0) hv
  change i.succAbove (SSet.stdSimplex.asOrderHom v 0) = i at h
  exact Fin.succAbove_ne i _ h

private abbrev leftFace : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (1 : Fin 2)

private abbrev rightFace : (Δ[0] : SSet.{0}) ⟶ Δ[1] := SSet.stdSimplex.δ (0 : Fin 2)

-- The mixed edge from the omitted left vertex to the omitted right vertex
-- lies outside the image of the canonical pushout comparison.
example :
    let comparison := pushout.desc (simplicialJoinBifunctor.map (leftFace ×ₘ 𝟙 Δ[1]))
      (simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ rightFace)) (joinSquare_isPullback leftFace rightFace).w
    Mono comparison ∧ ¬ Function.Surjective (comparison.app (op ⦋1⦌)) := by
  dsimp only
  let a := simplicialJoinBifunctor.map (leftFace ×ₘ 𝟙 Δ[1])
  let b := simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ rightFace)
  let comparison := pushout.desc a b (joinSquare_isPullback leftFace rightFace).w
  let Q := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
  change Mono comparison ∧ ¬ Function.Surjective (comparison.app (op ⦋1⦌))
  refine ⟨joinSquare_pushout_desc_mono leftFace rightFace, ?_⟩
  let d := op ⦋1⦌
  let cut := joinCutObject (.of ⦋1⦌) (1 : Fin 3)
  have hcut : cut.left = (op (.of ⦋0⦌), op (.of ⦋0⦌)) := joinCutObject_left _ _
  obtain ⟨x, hx⟩ := omittedVertex.{0} (1 : Fin 2) _ (congrArg Prod.fst hcut)
  obtain ⟨y, hy⟩ := omittedVertex.{0} (0 : Fin 2) _ (congrArg Prod.snd hcut)
  let edge := simplicialJoinDegreeEquiv (Δ[1] : SSet.{0}) Δ[1] d ⟨1, (x, y)⟩
  have absent : edge ∉ Q.obj d := by
    change ¬ (edge ∈ Set.range (a.app d) ∨ edge ∈ Set.range (b.app d))
    rintro (ha | hb)
    · exact hx ((simplicialJoin_map_mem_range_iff leftFace (𝟙 Δ[1]) d 1 (x, y)).1 ha).1
    · exact hy ((simplicialJoin_map_mem_range_iff (𝟙 Δ[1]) rightFace d 1 (x, y)).1 hb).2
  let toUnion := pushout.desc (Q.lift a le_sup_left) (Q.lift b le_sup_right)
    (joinSquare_union_isPushout leftFace rightFace).w
  have factor : toUnion ≫ Q.ι = comparison := by
    apply pushout.hom_ext <;> simp [toUnion, comparison]
  intro h
  obtain ⟨z, hz⟩ := h edge
  have hz' := ConcreteCategory.congr_hom (CC := fun T : Type ↦ T)
    (NatTrans.congr_app factor d) z
  change Q.ι.app d (toUnion.app d z) = comparison.app d z at hz'
  exact absent (hz'.trans hz ▸ (toUnion.app d z).property)

#print axioms joinSquare_monos
#print axioms joinSquare_isPullback
#print axioms joinSquare_union_isPushout
#print axioms joinSquare_pushout_desc_mono

end LeanFormalizations.Quasicategories.Cisinski3416
