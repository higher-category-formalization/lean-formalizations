module

import LeanFormalizations.Quasicategories.HalfAdjointCompletion
import LeanFormalizations.Quasicategories.RightAnodyneInterval
import LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Completion at the actual transpose homotopy

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.HalfAdjointCompletionTests

open Quasicategories HalfAdjointCompletion

noncomputable section

theorem order {X Y T : SSet.{v}} (φ : X ⟶ Y) (ψ : Y ⟶ X) (z : T ⟶ triples φ ψ) :
    run (leftCylinderEndpoint 0 T ≫ (families φ ψ T z).val.2.2) =
      run (z ≫ sigma φ ψ) ≫ (pre ψ).app X ∧
    run (leftCylinderEndpoint 1 T ≫ (families φ ψ T z).val.2.2) =
      run (z ≫ rho φ ψ) ≫ (ihom Y).map ψ := by
  obtain ⟨a, b⟩ := (families φ ψ T z).property
  rw [a, b, families_val]
  exact ⟨substitute_value _ _ _, postcompose_value _ _ _⟩

private theorem lift_vertex {U V : SSet.{v}} (p : U ⟶ V) (v : Δ[0] ⟶ V)
    (w : Δ[0] ⟶ Limits.pullback p v) : (w ≫ Limits.pullback.fst p v) ≫ p = v := by
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (w ≫ _) (𝟙 _), Category.id_comp]

theorem relative (b : Bool) {T U : SSet.{0}} (j : T ⟶ U) [Mono j]
    (a : T ⟶ triples (RightAnodyneInterval.vertex b) RightAnodyneInterval.collapse)
    (d : U ⟶ sigmas (RightAnodyneInterval.vertex b) RightAnodyneInterval.collapse)
    (sq : CommSq a j (sigma (RightAnodyneInterval.vertex b) RightAnodyneInterval.collapse) d) :
    ∃ e, j ≫ e = a ∧ e ≫ sigma (RightAnodyneInterval.vertex b) RightAnodyneInterval.collapse = d := by
  obtain ⟨h, k⟩ := RightAnodyneInterval.contractible.{0}
  let : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint
  have := trivial_sigma (RightAnodyneInterval.vertex b) _ k j (inferInstance : Mono j)
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
    {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
    [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

theorem transposes (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    (m : UnitChoice f g η) (n : CounitChoice f g ε) :
    ∃ D : CounitPasting f g η ε β m n,
      HasSimplicialHomotopyInverse
        (Limits.pullback.snd (sigma m.map n.map) (ofHomotopy D.trace.homotopy)) := by
  let : KanComplex (K f g) := cylinderMappingFiber_kanComplex _ _
  let : KanComplex (L g) := cylinderMappingFiber_kanComplex _ _
  obtain ⟨D⟩ := counit_pasting f g η ε β m n
  exact ⟨D, prescribed _ _ (transpose_inverse α β m n).2 _⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (m : UnitChoice i i (Identity.unit A)) (n : CounitChoice i i (Identity.counit A))
      (z : Δ[0] ⟶ triples m.map n.map)
      (β : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (D : CounitPasting i i _ _ β m n),
      z ≫ sigma m.map n.map = ofHomotopy D.trace.homotopy := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨m, n⟩ := choices i i (Identity.unit A) (Identity.counit A)
  obtain ⟨D, w, _, _⟩ := transposes α β m n
  exact ⟨m, n, _, β, D, lift_vertex _ _ w⟩

end

end LeanFormalizations.HalfAdjointCompletionTests
