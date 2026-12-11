module

public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import LeanFormalizations.Quasicategories.FirstOuterHornFilling
public import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns

/-!
# Cocartesian edges of left fibrations

The relative undercategory comparison along the initial vertex of an
edge defines its cocartesian lifting property. For a left fibration the
initial-vertex inclusion is ordinary anodyne, so the actual comparison
lifts against every monomorphism. The left one-horn provides the
required outgoing lift over each base edge.

[HTT §2.4.1 Cartesian edges](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L23-L29)
[HTT §2.4.2 Cartesian fibrations](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L301-L352)
-/

public section

open CategoryTheory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The cocartesian property of a simplicial edge is trivial Kan lifting
of its relative undercategory comparison over its initial vertex. -/
@[expose]
def IsCocartesianEdge {X Y : SSet.{u}} (p : X ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison (stdSimplex.δ (1 : Fin 2)) e p)

/-- An edge is cocartesian exactly when every first outer horn with that
initial edge lifts over its prescribed base simplex. -/
theorem isCocartesianEdge_iff_hasLift_firstOuterHorn {X Y : SSet.{u}} (p : X ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ X) : IsCocartesianEdge p e ↔
      ∀ (n : ℕ) {d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X} {c : Δ[0 + n + 2] ⟶ Y}
        (sq : CommSq d (horn (0 + n + 2) 0).ι p c),
        firstOuterHornInitialEdge n ≫ d = e → sq.HasLift :=
  rlp_monomorphisms_relativeEndpointComparison_iff_hasLift_firstOuterHorn p e

/-- A cocartesian fibration is an inner fibration with a cocartesian lift
of every base edge with prescribed source. -/
@[expose]
def cocartesianFibrations : MorphismProperty SSet.{u} := fun X Y p ↦
  SSet.innerFibrations p ∧
    ∀ (x : (Δ[0] : SSet.{u}) ⟶ X) (g : (Δ[1] : SSet.{u}) ⟶ Y),
      x ≫ p = stdSimplex.δ (1 : Fin 2) ≫ g →
      ∃ e : (Δ[1] : SSet.{u}) ⟶ X,
        stdSimplex.δ (1 : Fin 2) ≫ e = x ∧ e ≫ p = g ∧ IsCocartesianEdge p e

/-- Every edge of a left fibration is cocartesian. -/
theorem isCocartesianEdge_of_leftFibrations {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e :=
  rlp_monomorphisms_joinExtensionsRelativeComparison_of_anodyne _
    LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_initialVertexStdSimplexOne e p hp

/-- A left fibration is a cocartesian fibration. -/
theorem cocartesianFibrations_of_leftFibrations {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) : cocartesianFibrations p := by
  refine ⟨leftFibrations_le_innerFibrations _ hp, ?_⟩
  intro x g h
  let sq : CommSq x (stdSimplex.δ (1 : Fin 2)) p g := ⟨h⟩
  obtain ⟨fill⟩ := ((leftAnodyneExtensions_initialEndpoint p hp).sq_hasLift sq).exists_lift
  exact ⟨fill.l, fill.fac_left, fill.fac_right, isCocartesianEdge_of_leftFibrations p hp fill.l⟩

/-- A simplicial map is a left fibration exactly when it is a cocartesian
fibration and every edge is cocartesian. -/
theorem leftFibrations_iff_cocartesianFibrations_and_all_edges {X Y : SSet.{u}} (p : X ⟶ Y) :
    leftFibrations p ↔ cocartesianFibrations p ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCocartesianEdge p e := by
  constructor
  · intro hp
    exact ⟨cocartesianFibrations_of_leftFibrations p hp, isCocartesianEdge_of_leftFibrations p hp⟩
  · rintro ⟨⟨hInner, hLift⟩, hEdges⟩
    rintro _ _ _ @⟨n, i, hi⟩
    by_cases h0 : i = 0
    · subst i
      cases n with
      | zero =>
        apply (hasLiftingProperty_leftOneHorn_iff_initialEndpoint p).2
        refine ⟨fun {x g} sq ↦ ?_⟩
        obtain ⟨e, hSource, hBase, _⟩ := hLift x g sq.w
        exact CommSq.HasLift.mk' ⟨e, hSource, hBase⟩
      | succ n =>
        have hn : 0 + n + 2 = n + 1 + 1 := by omega
        have hFirst := hasLiftingProperty_firstOuterHorn_of_relativeComparisons p n
          (fun e ↦ hEdges e _ (monomorphisms.infer_property _))
        exact Eq.mp (congrArg (fun d ↦ HasLiftingProperty (horn d 0).ι p) hn) hFirst
    · exact hInner _ (horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.2 h0) hi)

end LeanFormalizations.Quasicategories
