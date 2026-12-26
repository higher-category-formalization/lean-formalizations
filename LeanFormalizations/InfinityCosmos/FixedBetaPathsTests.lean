module

import LeanFormalizations.InfinityCosmos.FixedBetaPaths
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Checks for the two-stage fiber at fixed β

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.FixedBetaPathsTests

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

theorem relative {K L : SSet.{v}} (m : K ⟶ L) [Mono m]
    (x : K ⟶ toPair f g η ε β α z) (y : L ⟶ cylinderMappingFiber ((p).app _ z) a)
    (h : x ≫ rightPath f g η ε β α z = m ≫ y) :
    ∃ w : L ⟶ toPair f g η ε β α z, w ≫ rightPath f g η ε β α z = y ∧
      m ≫ w ≫ endpoint f g η ε β α z = x ≫ endpoint f g η ε β α z := by
  have := trivial_trace f g η ε β α z m (inferInstanceAs (Mono m))
  have sq : CommSq x m (rightPath f g η ε β α z) y := ⟨h⟩
  exact ⟨sq.lift, sq.fac_right, by rw [← Category.assoc, sq.fac_left]⟩

omit [Quasicategory (sHom Y Y)] in
theorem roundTrip {K : SSet.{v}} (x : K ⟶ tetrahedra f g η ε α β) :
    (x ≫ (iterated f g η ε β α).hom) ≫ PathsToFiber.incl p a ≫ FixedBeta.forget f g η ε β =
      x ≫ (FiniteStage.fiber f g η ε α β).choose := by
  rw [← iterated_inv_inclusion, Category.assoc x, Category.assoc (iterated f g η ε β α).inv,
    Iso.hom_inv_id_assoc, inclusion_forget]

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (c : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (d : RightFiller i i (Identity.unit A) (Identity.counit A)),
      Nonempty (Δ[1] ⟶ PathsToFiber.fiber (FixedBeta.right i i _ _ c)
        (rightVertexEquiv i i _ _ d)) := by
  obtain ⟨d, c, _, _, ⟨w⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨c, d, ⟨SSet.const w ≫ (iterated i i _ _ c d).hom⟩⟩

end

end LeanFormalizations.FixedBetaPathsTests
