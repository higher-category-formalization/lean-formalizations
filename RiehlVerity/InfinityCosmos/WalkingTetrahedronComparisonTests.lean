module

import RiehlVerity.InfinityCosmos.WalkingTetrahedronComparison
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Limits SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.WalkingTetrahedronComparisonTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CoherentTriangles WalkingAdjunction
open Quasicategories PrescribedTriangle JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

local notation "V" => SimplicialCategory.homEquiv'

variable (φ : Adj.{v} → C)
  (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))
  (η : (sHom (φ high) (φ high)).Edge
    (V (φ high) (φ high) (𝟙 (of (φ high)))) (V (φ high) (φ high) (f ≫ g)))
  (ε : (sHom (φ low) (φ low)).Edge
    (V (φ low) (φ low) (g ≫ f)) (V (φ low) (φ low) (𝟙 (of (φ low)))))
  (p : Triangles (prescribed φ f g η ε))

local notation "O" => omega f g η ε (Prod.snd (fillerEquiv φ f g η ε p))
local notation "T" => tau f g η ε (Prod.fst (fillerEquiv φ f g η ε p))

theorem other_projection (q : Tetrahedra p) :
    yonedaEquiv.symm (jointVertexEquiv φ f g η ε p q) ≫ second O T ≫ missing T ≫ triangle _ =
      point _ _ (yonedaEquiv.symm q.μ) := by
  rw [second, ← pullback.condition_assoc]
  exact (projections φ f g η ε p q).2.2

theorem recover (z : (joint O T) _⦋0⦌) :
    let q := (jointVertexEquiv φ f g η ε p).symm z
    readPair O T z = (q.ω, q.τ) ∧
    yonedaEquiv.symm z ≫ first O T ≫ missing O ≫ triangle _ =
      point _ _ (yonedaEquiv.symm q.μ) := by
  intro q
  have a := readPair_jointVertexEquiv φ f g η ε p q
  have c := (projections φ f g η ε p q).2.2
  have h : jointVertexEquiv φ f g η ε p q = z := Equiv.apply_symm_apply _ _
  rw [h] at a c
  exact ⟨a, c⟩

theorem obstruction [Quasicategory (sHom (φ low) (φ low))]
    (x : (extensions O) _⦋0⦌) (y : (extensions T) _⦋0⦌)
    (h : π₀.mk ((missing O).app _ x) ≠ π₀.mk ((missing T).app _ y)) :
    IsEmpty (Tetrahedra p) :=
  ⟨fun q ↦ h ((CoherentTriangles.nonempty_iff φ f g η ε p x y).mp ⟨q⟩)⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ p : Triangles (prescribed (labels A A) i i (Identity.unit A) (Identity.counit A)),
      Nonempty (Tetrahedra p) := by
  let := quasicategoryInfinityCosmos.functorSpaceQuasicategory A A
  obtain ⟨r, l, _, _, h⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  let e := fillerEquiv (labels A A) i i (Identity.unit A) (Identity.counit A)
  refine ⟨e.symm (l, r), (jointVertexEquiv (labels A A) i i (Identity.unit A)
    (Identity.counit A) _).nonempty_congr.mpr ?_⟩
  rw [show fillerEquiv (labels A A) i i (Identity.unit A) (Identity.counit A)
    (e.symm (l, r)) = (l, r) from e.apply_symm_apply _]
  exact h

end

end LeanFormalizations.WalkingTetrahedronComparisonTests
