module

public import LeanFormalizations.Quasicategories.KanGeneratorSquare

/-!
# Prescribed successors for a cell of simplicial sets

For `i : K ⟶ L`, `p : X ⟶ Y`, and an old space of choices `O`, a map
`a : O ⟶ matching i p` prescribes a boundary on `K` and an image on `L`.
The successor is the pullback of the Leibniz cotensor over `a`. We keep the old
choice and both strict equations, also in families. To compare two successors,
we apply homotopy invariance of Kan cospans first to the matching objects and
then to the defining pullbacks. The maps comparing the two problems need not
be fibrations.

This is the coefficient-space calculation for the [strict relative extension
argument of HTT A.3.2.24](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3582-L3645).
The identification of the enriched restriction problem with these data is separate.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.KanCellSuccessor

open KanGeneratorSquare
noncomputable section

variable {K L X Y O : SSet.{u}} (i : K ⟶ L) (p : X ⟶ Y) (a : O ⟶ matching i p)

/-- Extend the old choices using the actual Leibniz map. -/
abbrev space := pullback (comparison i p) a

/-- The boundary projection of the matching equation. -/
theorem boundary_condition : pullback.fst (comparison i p) a ≫ (MonoidalClosed.pre i).app X =
    pullback.snd (comparison i p) a ≫ a ≫ pullback.fst _ _ := by
  simpa only [Category.assoc, comparison_fst] using congrArg
    (· ≫ pullback.fst ((ihom K).map p) ((MonoidalClosed.pre i).app Y))
    (pullback.condition (f := comparison i p) (g := a))

/-- The target projection of the matching equation. -/
theorem lower_condition : pullback.fst (comparison i p) a ≫ (ihom L).map p =
    pullback.snd (comparison i p) a ≫ a ≫ pullback.snd _ _ := by
  simpa only [Category.assoc, comparison_snd] using congrArg
    (· ≫ pullback.snd ((ihom K).map p) ((MonoidalClosed.pre i).app Y))
    (pullback.condition (f := comparison i p) (g := a))

/-- An old choice and an `L`-family with its prescribed boundary and lower image. -/
@[ext] structure Family (P : SSet.{u}) where
  old : P ⟶ O
  cell : L ⊗ P ⟶ X
  boundary : i ▷ P ≫ cell = uncurry (old ≫ a ≫ pullback.fst _ _)
  lower : cell ≫ p = uncurry (old ≫ a ≫ pullback.snd _ _)

/-- Maps from an arbitrary parameter classify strict families, not just their vertices. -/
def familyEquiv (P : SSet.{u}) : (P ⟶ space i p a) ≃ Family i p a P where
  toFun z :=
    { old := z ≫ pullback.snd _ _
      cell := uncurry (z ≫ pullback.fst _ _)
      boundary := by
        rw [← uncurry_pre_app, Category.assoc, boundary_condition i p a, Category.assoc]
      lower := by
        rw [← uncurry_natural_right, Category.assoc, lower_condition i p a, Category.assoc] }
  invFun d := pullback.lift (curry d.cell) d.old (by
    apply pullback.hom_ext
    · rw [Category.assoc, comparison_fst, curry_pre_app, d.boundary, curry_uncurry, Category.assoc]
    · rw [Category.assoc, comparison_snd, ← curry_natural_right, d.lower, curry_uncurry, Category.assoc])
  left_inv z := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · exact pullback.lift_snd ..
  right_inv d := by
    apply Family.ext
    · exact pullback.lift_snd ..
    · dsimp only
      rw [pullback.lift_fst, uncurry_curry]

/-- Restricting the parameter retains the old choice and restricts the uncurried cell. -/
theorem familyEquiv_pre {P Q : SSet.{u}} (r : Q ⟶ P) (z : P ⟶ space i p a) :
    (familyEquiv i p a Q (r ≫ z)).old = r ≫ (familyEquiv i p a P z).old ∧
    (familyEquiv i p a Q (r ≫ z)).cell = L ◁ r ≫ (familyEquiv i p a P z).cell := by
  refine ⟨Category.assoc r z (pullback.snd (comparison i p) a), ?_⟩
  change uncurry ((r ≫ z) ≫ pullback.fst (comparison i p) a) = _
  rw [Category.assoc, uncurry_natural_left]
  rfl

/-- The projection to the old choices is a fibration even if they do not form a Kan complex. -/
theorem projection_fibration [Mono i] [Fibration p] : Fibration (pullback.snd (comparison i p) a) := by
  let : Fibration (comparison i p) := fibration_pullbackObjObjπ _
  exact kanFibration_pullback_snd (comparison i p) a

/-- A Kan old space gives a Kan successor. -/
theorem space_kan [Mono i] [Fibration p] [O.KanComplex] : (space i p a).KanComplex := by
  let := projection_fibration i p a
  exact isFibrant_of_fibration (pullback.snd (comparison i p) a)

variable {X' Y' O' : SSet.{u}} {p' : X' ⟶ Y'} {u₀ : X ⟶ X'} {v : Y ⟶ Y'}
  (w : CommSq p u₀ v p') (a' : O' ⟶ matching i p') (k : O ⟶ O')
  (ha : a ≫ vertical i w = k ≫ a')

/-- Change the old parameter and the cell coefficients on their two original projections. -/
def map : space i p a ⟶ space i p' a' :=
  pullback.map (comparison i p) a (comparison i p') a' ((ihom L).map u₀) k
    (vertical i w) (square i w).w ha

@[reassoc (attr := simp)] theorem map_fst : map i p a w a' k ha ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (ihom L).map u₀ := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem map_snd : map i p a w a' k ha ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ k := pullback.lift_snd ..

/-- The classified family really is postcomposed by `u₀` on the cell and by `k` on old data. -/
theorem familyEquiv_map {P : SSet.{u}} (z : P ⟶ space i p a) :
    (familyEquiv i p' a' P (z ≫ map i p a w a' k ha)).old = (familyEquiv i p a P z).old ≫ k ∧
    (familyEquiv i p' a' P (z ≫ map i p a w a' k ha)).cell = (familyEquiv i p a P z).cell ≫ u₀ := by
  constructor
  · change (z ≫ map i p a w a' k ha) ≫ pullback.snd (comparison i p') a' =
      (z ≫ pullback.snd (comparison i p) a) ≫ k
    rw [Category.assoc, map_snd, Category.assoc]
  · change uncurry ((z ≫ map i p a w a' k ha) ≫ pullback.fst (comparison i p') a') =
      uncurry (z ≫ pullback.fst (comparison i p) a) ≫ u₀
    rw [Category.assoc, map_fst, ← Category.assoc, uncurry_natural_right]

variable [Fibration p] [Fibration p'] [X.KanComplex] [Y.KanComplex]
  [X'.KanComplex] [Y'.KanComplex]

/-- Both matching cospans have a fibrational leg. Their comparison maps need only
be homotopy equivalences, not fibrations. -/
theorem matching_inverse (hu : HasSimplicialHomotopyInverse u₀) (hv : HasSimplicialHomotopyInverse v) :
    HasSimplicialHomotopyInverse (vertical i w) := by
  have hf : (ihom K).map u₀ ≫ (ihom K).map p' = (ihom K).map p ≫ (ihom K).map v := by
    rw [← Functor.map_comp, ← Functor.map_comp, w.w]
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans ((ihom L).map v) ((ihom K).map u₀)
    ((ihom K).map v) ((MonoidalClosed.pre i).naturality v) hf
    (power_homotopyInverse L hv) (power_homotopyInverse K hu) (power_homotopyInverse K hv)

/-- The actual comparison of successors has a simplicial homotopy inverse. No inverse is
required to respect the prescribed data on the nose. -/
theorem map_inverse [Mono i] [O.KanComplex] [O'.KanComplex] (hk : HasSimplicialHomotopyInverse k)
    (hu : HasSimplicialHomotopyInverse u₀) (hv : HasSimplicialHomotopyInverse v) :
    HasSimplicialHomotopyInverse (map i p a w a' k ha) := by
  let := matching_kan i p
  let := matching_kan i p'
  let : Fibration (comparison i p) := fibration_pullbackObjObjπ _
  let : Fibration (comparison i p') := fibration_pullbackObjObjπ _
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans k ((ihom L).map u₀) (vertical i w)
    ha.symm (square i w).w.symm hk (power_homotopyInverse L hu) (matching_inverse i p w hu hv)

end
end LeanFormalizations.Quasicategories.KanCellSuccessor
