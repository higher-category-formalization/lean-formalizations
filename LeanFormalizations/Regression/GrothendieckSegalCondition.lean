module

import LeanFormalizations.Quasicategories.GrothendieckSegalCondition

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.GrothendieckSegalConditionTests

open SimplexCoordinate

-- The predicate uses literal precomposition for arbitrary raw X.
example (X : SSet.{u}) (n : ℕ) (f : (Δ[n] : SSet.{u}) ⟶ X) :
    grothendieckSegalRestriction X n f = (spineSubcomplex.{u} n).ι ≫ f := rfl

example (X : SSet.{u}) :
    HasGrothendieckSegalCondition X ↔
      ∀ n : ℕ, 2 ≤ n → Function.Bijective
        (fun f : (Δ[n] : SSet.{u}) ⟶ X ↦
          (⨆ i : Fin n, stdSimplex.face.{u} {i.castSucc, i.succ}).ι ≫ f) :=
  hasGrothendieckSegalCondition_iff_faceUnion X

-- Moving ordinary standard-simplex targets, using the actual geometric
-- restriction of every ordinal map and full faithfulness of stdSimplex.
private theorem standardSimplex_condition (m : ℕ) :
    HasGrothendieckSegalCondition (Δ[m] : SSet.{u}) := by
  intro n _
  let A := spineSubcomplex.{u} n
  have hA : ContainsSpine A := (spine_le_iff A).mp le_rfl
  have hR : Function.Bijective (restrict A (n := m)) :=
    (restrictionEquiv A hA m).bijective
  have hM : Function.Bijective
      (fun θ : ⦋n⦌ ⟶ ⦋m⦌ ↦ stdSimplex.{u}.map θ) :=
    stdSimplex.fullyFaithful.map_bijective _ _
  constructor
  · intro f g e
    obtain ⟨θ, rfl⟩ := hM.2 f
    obtain ⟨η, rfl⟩ := hM.2 g
    exact congrArg (fun q : ⦋n⦌ ⟶ ⦋m⦌ ↦ stdSimplex.{u}.map q) (hR.1 e)
  · intro f
    obtain ⟨θ, hθ⟩ := hR.2 f
    exact ⟨stdSimplex.{u}.map θ, hθ⟩

example (m : ℕ) : HasGrothendieckSegalCondition (Δ[m] : SSet.{u}) :=
  standardSimplex_condition m

private abbrev spineTwo := spineSubcomplex.{u} 2

private def topTwo : (Δ[2] : SSet.{u}) _⦋2⦌ :=
  stdSimplex.objEquiv.symm (𝟙 _)

-- The top 2-simplex is in neither closed consecutive edge face.
private theorem topTwo_notMem : topTwo.{u} ∉ (spineTwo.{u}).obj (op ⦋2⦌) := by
  intro h
  change topTwo.{u} ∈ (spineSubcomplex.{u} 2).obj (op ⦋2⦌) at h
  rw [spine_succ_eq 1, Subfunctor.iSup_obj, Set.mem_iUnion] at h
  obtain ⟨i, hi⟩ := h
  have allVertices := (stdSimplex.mem_face_iff _ topTwo.{u}).mp hi
  have h₀ := allVertices (0 : Fin 3)
  have h₂ := allVertices (2 : Fin 3)
  change (0 : Fin 3) ∈ ({i.castSucc, i.succ} : Finset (Fin 3)) at h₀
  change (2 : Fin 3) ∈ ({i.castSucc, i.succ} : Finset (Fin 3)) at h₂
  have impossible : ∀ j : Fin 2, ¬ ((0 : Fin 3) ∈
      ({j.castSucc, j.succ} : Finset (Fin 3)) ∧
        (2 : Fin 3) ∈ ({j.castSucc, j.succ} : Finset (Fin 3))) := by decide
  exact impossible i ⟨h₀, h₂⟩

-- The actual identity map of the geometric two-spine cannot extend across
-- the standard 2-simplex, a negative test at the lowest required degree.
example : ¬ HasGrothendieckSegalCondition (spineTwo.{u} : SSet.{u}) := by
  intro h
  obtain ⟨f, hf⟩ := (h 2 (by decide)).2 (𝟙 (spineTwo.{u} : SSet.{u}))
  change (spineTwo.{u}).ι ≫ f = 𝟙 _ at hf
  have hrestrict :
      grothendieckSegalRestriction (Δ[2] : SSet.{u}) 2 (f ≫ (spineTwo.{u}).ι) =
        grothendieckSegalRestriction (Δ[2] : SSet.{u}) 2 (𝟙 _) := by
    change (spineTwo.{u}).ι ≫ (f ≫ (spineTwo.{u}).ι) = (spineTwo.{u}).ι ≫ 𝟙 _
    rw [← Category.assoc, hf, Category.id_comp, Category.comp_id]
  have hcomp : f ≫ (spineTwo.{u}).ι = 𝟙 _ :=
    (standardSimplex_condition 2 2 (by decide)).1 hrestrict
  have heval := congrArg
    (fun g : (Δ[2] : SSet.{u}) ⟶ (Δ[2] : SSet.{u}) ↦ g.app (op ⦋2⦌) topTwo.{u})
      hcomp
  change (f.app (op ⦋2⦌) topTwo.{u}).val = topTwo.{u} at heval
  exact topTwo_notMem (heval ▸ (f.app (op ⦋2⦌) topTwo.{u}).property)

end LeanFormalizations.Quasicategories.GrothendieckSegalConditionTests
