module

import LeanFormalizations.InfinityCosmos.PrescribedAlphaTrace
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Relative lifts in both directions

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.PrescribedAlphaTraceTests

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
    (x : K ⟶ traces f g η ε β α z) (y : L ⟶ tetrahedra f g η ε α β)
    (h : x ≫ joint f g η ε β α z = m ≫ y) :
    ∃ w : L ⟶ traces f g η ε β α z, w ≫ joint f g η ε β α z = y ∧
      m ≫ w ≫ fromAlpha f g η ε β α z = x ≫ fromAlpha f g η ε β α z := by
  have := trivial_joint f g η ε β α z m (inferInstanceAs (Mono m))
  have sq : CommSq x m (joint f g η ε β α z) y := ⟨h⟩
  exact ⟨sq.lift, sq.fac_right, by rw [← Category.assoc, sq.fac_left]⟩

theorem prescribed {K L : SSet.{v}} (m : K ⟶ L) [Mono m]
    (x : K ⟶ traces f g η ε β α z) (y : L ⟶ cylinderMappingFiber a ((p).app _ z))
    (h : x ≫ fromAlpha f g η ε β α z = m ≫ y) :
    ∃ w : L ⟶ traces f g η ε β α z, w ≫ fromAlpha f g η ε β α z = y ∧
      m ≫ w ≫ joint f g η ε β α z = x ≫ joint f g η ε β α z := by
  have := trivial_fromAlpha f g η ε β α z m (inferInstanceAs (Mono m))
  have sq : CommSq x m (fromAlpha f g η ε β α z) y := ⟨h⟩
  exact ⟨sq.lift, sq.fac_right, by rw [← Category.assoc, sq.fac_left]⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (c : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (d : RightFiller i i (Identity.unit A) (Identity.counit A))
      (w : (FixedBeta.space i i _ _ c).obj (Opposite.op ⦋0⦌)),
      Nonempty ((rightSpace i i _ _).Edge (rightVertexEquiv i i _ _ d)
        ((FixedBeta.right i i _ _ c).app _ w)) := by
  obtain ⟨d, c, _, _, h⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨w⟩ := exists_start i i _ _ c d
  exact ⟨c, d, w, (fromAlpha_iff i i _ _ c d w).mp h⟩

end

end LeanFormalizations.PrescribedAlphaTraceTests
