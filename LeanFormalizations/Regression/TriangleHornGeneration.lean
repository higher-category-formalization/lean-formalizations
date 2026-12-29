module

import LeanFormalizations.Quasicategories.TriangleHornGeneration

open CategoryTheory MorphismProperty MonoidalCategory Opposite
open LeanFormalizations.Quasicategories SSet
open scoped Simplicial

namespace LeanFormalizations.Regression.TriangleHornGeneration

/-- A genuine higher-dimensional horn is an arrow retract of the actual
subcomplex union obtained by taking its product with the triangle horn. -/
noncomputable example :
    RetractArrow (horn.{0} 3 2).ι (triangleHorn.unionProd (horn 3 2)).ι :=
  innerHornRetractTriangleHornProduct 2 (by decide) (by decide)

/-- A downstream module can use and recognize both generator predicates. -/
example (n : ℕ) : triangleHornBoundaryProducts (triangleHorn.unionProd.{0} ∂Δ[n]).ι :=
  mem_triangleHornBoundaryProducts n

example {X Y : SSet.{0}} {i : X ⟶ Y} [Mono i]
    (square : (curriedTensor SSet.{0}).PushoutObjObj triangleHorn.ι i) :
    ∃ (j : Arrow SSet.{0}) (_ : Mono j.hom)
      (product : (curriedTensor SSet.{0}).PushoutObjObj triangleHorn.ι j.hom),
      Arrow.mk square.ι = Arrow.mk product.ι :=
  (triangleHornMonoProducts_iff _).1 (mem_triangleHornMonoProducts square)

/-- At the middle vertex of a higher horn, the packaged section has triangle
coordinate one. -/
example (x : (Δ[3] : SSet.{0}) _⦋0⦌) (hx : x 0 = 2) :
    (((innerHornRetractTriangleHornProduct (2 : Fin 4) (by decide) (by decide)).i.right).app
      (op ⦋0⦌) x).1 0 = 1 := by
  rw [innerHornRetractTriangleHornProduct_i_right, triangleHornSection_app_fst, hx]
  decide

/-- The packaged retraction maps the middle row to the specified vertex. -/
example (x : (Δ[2] ⊗ Δ[3] : SSet.{0}) _⦋0⦌) (hx : x.1 0 = 1) :
    let r : (Δ[2] ⊗ Δ[3] : SSet.{0}) ⟶ Δ[3] :=
      (innerHornRetractTriangleHornProduct (2 : Fin 4) (by decide) (by decide)).r.right
    (r.app (op ⦋0⦌) x) 0 = 2 := by
  dsimp only
  rw [innerHornRetractTriangleHornProduct_r_right, triangleHornRetraction_app_apply, hx]
  simp

/-- Lifts against the triangle-horn boundary products detect all inner
fibrations on arbitrary simplicial sets. -/
example {X Y : SSet.{0}} (p : X ⟶ Y) (hp : triangleHornBoundaryProducts.rlp p) :
    InnerFibration p := by
  rw [rlp_triangleHornBoundaryProducts_eq, rlp_triangleHornMonoProducts_eq] at hp
  exact (innerFibration_iff p).2 hp

end LeanFormalizations.Regression.TriangleHornGeneration
