module

import LeanFormalizations.Quasicategories.RVLeibnizJoin

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RVLeibnizJoin

universe u

namespace RVLeibnizJoinTests

noncomputable section

/-- Both arms really are the original joins, not abstract pushout witnesses. -/
theorem actual_arms {A B X Y : SSet.{u}} (a : A ⟶ X) (b : B ⟶ Y) :
    (pushout.inl _ _ ≫ leibnizJoin a b = simplicialJoinBifunctor.map (a ×ₘ 𝟙 Y)) ∧
    (pushout.inr _ _ ≫ leibnizJoin a b = simplicialJoinBifunctor.map (𝟙 X ×ₘ b)) :=
  ⟨inl_leibnizJoin a b, inr_leibnizJoin a b⟩

/-- The two original arrow isomorphisms for every allowable pair of dimensions
and every horn index, without an inner-horn restriction. -/
def both_hands (m n : ℕ) (i : Fin (n + 2)) :
    (Arrow.mk (leibnizJoin (SSet.horn.{u} (n + 1) i).ι (SSet.boundary m).ι) ≅
      Arrow.mk (SSet.horn (m + n + 2) (leftIndex m n i)).ι) ×
    (Arrow.mk (leibnizJoin (SSet.boundary.{u} m).ι (SSet.horn (n + 1) i).ι) ≅
      Arrow.mk (SSet.horn (m + n + 2) (rightIndex m n i)).ι) :=
  (hornBoundaryArrowIso m n i, boundaryHornArrowIso m n i)

/-- Boundary dimension zero and genuine dimension-one horns on both sides. -/
def right_zero_first :
    Arrow.mk (leibnizJoin (SSet.boundary.{u} 0).ι (SSet.horn 1 (0 : Fin 2)).ι) ≅
      Arrow.mk (SSet.horn 2 (1 : Fin 3)).ι :=
  boundaryHornArrowIso 0 0 0

def right_zero_last :
    Arrow.mk (leibnizJoin (SSet.boundary.{u} 0).ι (SSet.horn 1 (1 : Fin 2)).ι) ≅
      Arrow.mk (SSet.horn 2 (2 : Fin 3)).ι :=
  boundaryHornArrowIso 0 0 1

def left_zero_first :
    Arrow.mk (leibnizJoin (SSet.horn.{u} 1 (0 : Fin 2)).ι (SSet.boundary 0).ι) ≅
      Arrow.mk (SSet.horn 2 (0 : Fin 3)).ι :=
  hornBoundaryArrowIso 0 0 0

def left_zero_last :
    Arrow.mk (leibnizJoin (SSet.horn.{u} 1 (1 : Fin 2)).ι (SSet.boundary 0).ι) ≅
      Arrow.mk (SSet.horn 2 (1 : Fin 3)).ι :=
  hornBoundaryArrowIso 0 0 1

/-- Positive boundary dimension, and the outer horn of a 2-simplex. -/
def right_positive_last :
    Arrow.mk (leibnizJoin (SSet.boundary.{u} 1).ι (SSet.horn 2 (2 : Fin 3)).ι) ≅
      Arrow.mk (SSet.horn 4 (4 : Fin 5)).ι :=
  boundaryHornArrowIso 1 1 2

def left_positive_first :
    Arrow.mk (leibnizJoin (SSet.horn.{u} 2 (0 : Fin 3)).ι (SSet.boundary 1).ι) ≅
      Arrow.mk (SSet.horn 4 (0 : Fin 5)).ι :=
  hornBoundaryArrowIso 1 1 0

/-- The moving omitted-face coordinate distinguishes the first and last
dimension-one horns after joining with the boundary of a vertex. -/
theorem right_omitted_face_moves :
    (SSet.stdSimplex.objEquiv.{u} (m := op ⦋1⦌)).symm
      (SimplexCategory.δ (1 : Fin 3)) ∉
        (SSet.horn 2 (rightIndex 0 0 0)).obj (op ⦋1⦌) ∧
    (SSet.stdSimplex.objEquiv.{u} (m := op ⦋1⦌)).symm
      (SimplexCategory.δ (1 : Fin 3)) ∈
        (SSet.horn 2 (rightIndex 0 0 1)).obj (op ⦋1⦌) := by
  constructor
  · exact (SSet.objEquiv_symm_δ_notMem_horn_iff (1 : Fin 3) (rightIndex 0 0 0)).2 rfl
  · exact (SSet.objEquiv_symm_δ_mem_horn_iff (1 : Fin 3) (rightIndex 0 0 1)).2 (by decide)

/-- Distinguish the correct unchanged left index from the erroneous shifted
index, using actual membership of the omitted codimension-one face. -/
theorem left_index_not_shifted :
    (SSet.stdSimplex.objEquiv.{u} (m := op ⦋1⦌)).symm
      (SimplexCategory.δ (0 : Fin 3)) ∉
        (SSet.horn 2 (leftIndex 0 0 0)).obj (op ⦋1⦌) ∧
    (SSet.stdSimplex.objEquiv.{u} (m := op ⦋1⦌)).symm
      (SimplexCategory.δ (0 : Fin 3)) ∈
        (SSet.horn 2 (rightIndex 0 0 0)).obj (op ⦋1⦌) := by
  constructor
  · exact (SSet.objEquiv_symm_δ_notMem_horn_iff (0 : Fin 3) (leftIndex 0 0 0)).2 rfl
  · exact (SSet.objEquiv_symm_δ_mem_horn_iff (0 : Fin 3) (rightIndex 0 0 0)).2 (by decide)

end

end RVLeibnizJoinTests

#print axioms RVLeibnizJoinTests.actual_arms
#print axioms RVLeibnizJoinTests.both_hands
#print axioms RVLeibnizJoinTests.right_zero_first
#print axioms RVLeibnizJoinTests.right_zero_last
#print axioms RVLeibnizJoinTests.left_zero_first
#print axioms RVLeibnizJoinTests.left_zero_last
#print axioms RVLeibnizJoinTests.right_positive_last
#print axioms RVLeibnizJoinTests.left_positive_first
#print axioms RVLeibnizJoinTests.right_omitted_face_moves
#print axioms RVLeibnizJoinTests.left_index_not_shifted
