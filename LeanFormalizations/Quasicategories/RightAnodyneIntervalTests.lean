module

import LeanFormalizations.Quasicategories.RightAnodyneInterval

open CategoryTheory Limits MorphismProperty MonoidalCategory SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightAnodyneIntervalTests

open RightAnodyneInterval

noncomputable section

universe u

private theorem distinct : vertex.{u} false ≠ vertex true := by
  intro h
  have h₀ := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} ↦
    (collapse ≫ f).app (Opposite.op ⦋0⦌) coherentIso.x₁) h
  change coherentIso.x₀ = coherentIso.x₁ at h₀
  exact Bool.false_ne_true (congrArg (fun x : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (x.obj 0)) h₀)

-- The coordinate order is part of the test, even when X is non-Kan.
private theorem point (b : Bool) :
    (pointIso (Δ[1] : SSet.{0})).inv ≫ (endpoint b).app Δ[1] = vertex b ▷ Δ[1] ∧
    (endpoint b).app (Δ[1] : SSet.{0}) ≫ projection.app Δ[1] = 𝟙 _ := by
  constructor
  · rw [endpoint_eq, Iso.inv_hom_id_assoc]
  · simp [endpoint, projection]

private theorem zero (b : Bool) :
    generators (box.{u} b 0).ι ∧ rightAnodyneExtensions (box.{u} b 0).ι :=
  ⟨Or.inl (ofHoms.mk (b, 0)), endpoint_product b _⟩

-- A right fibration lifts against both endpoints, in every dimension.
private theorem lifts {A B : SSet.{u}} (p : A ⟶ B) (hp : rightFibrations p)
    (b : Bool) (n : ℕ) : HasLiftingProperty (box b n).ι p := by
  rw [← generators_rlp] at hp
  exact hp _ (Or.inl (ofHoms.mk (b, n)))

-- The boundary axiom applies to a nontrivial endpoint box as well.
private theorem twice (sq : (curriedTensor SSet).PushoutObjObj ends (box.{u} true 1).ι) :
    rightAnodyneExtensions sq.ι :=
  intervalAnodyne.an2 _ (endpoint_product true (box true 1)) sq

private theorem horn (W : MorphismProperty SSet.{u}) (h : IsIntervalAnodyne W)
    (hG : rightHornInclusions ≤ W) : W Λ[1, 1].ι ∧ W (box false 2).ι :=
  ⟨hG _ (rightHornInclusions.intro (n := 0) 1 (by decide)),
    isLeast.2 ⟨h, hG⟩ _ (endpoint_product false (box false 2))⟩

-- In contrast to J′, the first vertex of the ordinary edge is excluded.
private theorem directed :
    ¬ generators.{0}.rlp.llp (stdSimplex.δ (1 : Fin 2)) := by
  rw [← presentation.2.2]
  exact fun h ↦ not_isRightCofinal_initialEndpoint (isRightCofinal_of_rightAnodyne h)

private theorem sameClosure (W : MorphismProperty SSet.{u}) (h : CellClosed W) :
    rightHornInclusions ≤ W ↔ generators ≤ W := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ le_sup_right.trans hw⟩
  exact (least_cells generators le_sup_right le_rfl).1.2.trans
    ((least_cells rightHornInclusions le_rfl le_sup_right).2 ⟨h, hw⟩)

end

end LeanFormalizations.Quasicategories.RightAnodyneIntervalTests
