module

import LeanFormalizations.InfinityCosmos.RightTrianglePathCriterion
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Endpoint lifting and the common-face obstruction

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.RightTrianglePathCriterionTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories
open FiniteStage PrescribedTriangle

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
    (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
    [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

open FixedBeta

variable (β : LeftFiller f g η ε) (α : RightFiller f g η ε)
  (z : (FixedBeta.space f g η ε β).obj (Opposite.op ⦋0⦌))

local notation "p" => FixedBeta.right f g η ε β
local notation "a" => rightVertexEquiv f g η ε α

open JointTetrahedron

theorem relative {K L : SSet.{v}} (m : K ⟶ L) [Mono m]
    (x : K ⟶ toPair f g η ε β α z) (y : L ⟶ tetrahedra f g η ε α β)
    (h : x ≫ endpoint f g η ε β α z = m ≫ y) :
    ∃ w : L ⟶ toPair f g η ε β α z, w ≫ endpoint f g η ε β α z = y ∧
      m ≫ w ≫ rightPath f g η ε β α z = x ≫ rightPath f g η ε β α z := by
  have := trivial_endpoint f g η ε β α z m (inferInstanceAs (Mono m))
  have sq : CommSq x m (endpoint f g η ε β α z) y := ⟨h⟩
  exact ⟨sq.lift, sq.fac_right, by rw [← Category.assoc, sq.fac_left]⟩

/-- The path test agrees with the independent common-face obstruction. -/
theorem obstruction (x : (extensions (omega f g η ε α)) _⦋0⦌)
    (y : (extensions (tau f g η ε β)) _⦋0⦌) :
    Nonempty ((rightSpace f g η ε).Edge ((p).app _ z) a) ↔
      π₀.mk ((missing (omega f g η ε α)).app _ x) =
        π₀.mk ((missing (tau f g η ε β)).app _ y) :=
  (criterion f g η ε β α z).symm.trans (joint_iff _ _ x y)

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (c : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (d : RightFiller i i (Identity.unit A) (Identity.counit A))
      (w : (FixedBeta.space i i _ _ c).obj (Opposite.op ⦋0⦌)),
      Nonempty ((rightSpace i i _ _).Edge ((FixedBeta.right i i _ _ c).app _ w)
        (rightVertexEquiv i i _ _ d)) := by
  obtain ⟨d, c, _, _, h⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨w⟩ := exists_start i i _ _ c d
  exact ⟨c, d, w, (criterion i i _ _ c d w).mp h⟩

end

end LeanFormalizations.RightTrianglePathCriterionTests
