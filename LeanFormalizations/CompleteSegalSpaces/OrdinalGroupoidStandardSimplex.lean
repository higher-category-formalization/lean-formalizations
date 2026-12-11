module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Standard simplices inside ordinal-groupoid weights

The ordinal-groupoid weights in Riehl–Verity Proposition E.2.2(ii) have
all vertex tuples as simplices. A standard simplex embeds by keeping
exactly its original vertex tuple. Contracting both objects towards
vertex zero gives compatible homotopies along the standard interval, so
the inclusion is ordinary anodyne. In degree one this gives the Kan
extension used in the proof of Riehl–Verity Corollary 1.1.16 after identifying
the ordinal-groupoid weight with the walking isomorphism.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

open SSet

/-- Embed the standard simplex into the ordinal-groupoid weight on the same vertices. -/
@[expose]
def simplexToOrdinalGroupoid :
    SSet.stdSimplex.{u} ⟶ ordinalGroupoidNerve.{u} where
  app n :=
    { app d := ↾fun x ↦ Codiscrete.functor (fun k ↦ ULift.up (stdSimplex.asOrderHom x k))
      naturality _ _ f := by
        apply ConcreteCategory.hom_ext
        intro x
        exact CategoryTheory.Functor.ext (fun _ ↦ rfl) }
  naturality m n f := by
    ext d x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

/-- The map into the ordinal-groupoid weight is injective on simplices. -/
theorem mono_simplexToOrdinalGroupoid_app (n : SimplexCategory) :
    Mono (simplexToOrdinalGroupoid.{u}.app n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  apply ConcreteCategory.mono_of_injective
  intro x y h
  apply stdSimplex.ext
  intro k
  exact congrArg (fun σ : (ordinalGroupoidNerve.obj n).obj d ↦ (σ.obj k).as.down) h

private def compressedVertices {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj d) (t : (Δ[1] : SSet.{u}).obj d) :
    Fin (d.unop.len + 1) →o Fin (n + 1) where
  toFun k := if stdSimplex.asOrderHom t k = 0 then 0 else stdSimplex.asOrderHom x k
  monotone' := by
    intro i j h
    dsimp only
    split
    · exact Fin.zero_le _
    · rename_i h'
      have ht := (stdSimplex.asOrderHom t).monotone h
      have hj : stdSimplex.asOrderHom t j ≠ 0 := by
        intro h0
        rw [h0] at ht
        exact h' (Fin.le_zero_iff.mp ht)
      rw [ite_eq_right hj]
      exact (stdSimplex.asOrderHom x).monotone h

private def simplexContraction (n : ℕ) : (Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[n] where
  app d := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (compressedVertices x.1 x.2))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro k
    rfl

private def groupoidContraction (n : ℕ) :
    ordinalGroupoidNerve.{u}.obj ⦋n⦌ ⊗ Δ[1] ⟶ ordinalGroupoidNerve.obj ⦋n⦌ where
  app d := ↾fun x ↦ Codiscrete.functor fun k ↦ ULift.up
    (if stdSimplex.asOrderHom x.2 k = 0 then 0 else (x.1.obj k).as.down)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

/-- The standard-simplex inclusion into the ordinal-groupoid weight is an ordinary
anodyne extension in every dimension, including dimension zero. -/
theorem anodyneExtensions_simplexToOrdinalGroupoid (n : ℕ) :
    anodyneExtensions (simplexToOrdinalGroupoid.{u}.app ⦋n⦌) := by
  let f := simplexToOrdinalGroupoid.{u}.app ⦋n⦌
  let : Mono f := mono_simplexToOrdinalGroupoid_app _
  let r : ordinalGroupoidNerve.{u}.obj ⦋n⦌ ⟶ Δ[n] :=
    SSet.const (stdSimplex.obj₀Equiv.symm 0)
  apply anodyneExtensions_of_compatible_deformation r (groupoidContraction n)
    (simplexContraction n)
  · ext d x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
  · ext d x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)
  · ext d x
    apply stdSimplex.ext
    intro k
    rfl
  · ext d x
    apply stdSimplex.ext
    intro k
    rfl
  · ext d x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl)

-- The inner coface sends the two vertices of the edge to vertices zero and two.
example :
    (let edge := (stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫
          simplexToOrdinalGroupoid.{u}.app ⦋2⦌).app (op ⦋1⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
     (edge.obj 0).as.down = 0 ∧ (edge.obj 1).as.down = 2) :=
  ⟨rfl, rfl⟩

end LeanFormalizations.CompleteSegalSpaces
