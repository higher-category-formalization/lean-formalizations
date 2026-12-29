module

public import LeanFormalizations.Quasicategories.CofreeHomProbe
public import LeanFormalizations.Quasicategories.EnrichedColimitObjects
public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
public import Mathlib.AlgebraicTopology.ModelCategory.Basic

/-!
# Simplicial-category cofibrations are monic on Homs

[HTT Remark A.3.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879),
for simplicial enrichment. Rather than choosing a cellular presentation for a
given left map, embed its source in a category with lifting against the mixed
generators on its projection to the point. The embedding records every original
simplex at its identity coordinate; the extra absorbing value also works for
empty mapping spaces.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (toUnit)
open scoped Simplicial

universe u w

namespace LeanFormalizations.Quasicategories.HomMonicCofibrations

open RightMappingComparison SimplicialCategoryGenerators CofreeHomProbe EnrichedColimitObjects
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Same objects; coefficient Homs in degree `d` have one extra absorbing value. -/
def Padded (C : SCat.{u}) (_d : SimplexCategoryᵒᵖ) : Type u := C

variable (C : SCat.{u}) (d : SimplexCategoryᵒᵖ)

/-- Composition of old simplices uses original enriched composition. -/
def padComp {x y z : C} : Option ((x ⟶[SSet] y).obj d) → Option ((y ⟶[SSet] z).obj d) → Option ((x ⟶[SSet] z).obj d)
  | some f, some g => some ((eComp SSet x y z).app d (f,g))
  | _, _ => none

instance paddedCategory : Category.{u} (Padded C d) where
  Hom x y := Option (((show C from x) ⟶[SSet] (show C from y)).obj d)
  id x := some ((eId SSet (show C from x)).app d PUnit.unit)
  comp f g := padComp C d f g
  id_comp := by
    intro x y a; cases a with
    | none => rfl
    | some f => exact congrArg some congr($(e_id_comp SSet (show C from x) (show C from y)).app d f)
  comp_id := by
    intro x y a; cases a with
    | none => rfl
    | some f => exact congrArg some congr($(e_comp_id SSet (show C from x) (show C from y)).app d f)
  assoc := by
    intro a b c e f g h
    cases f <;> cases g <;> cases h <;> try rfl
    exact congrArg some congr($(e_assoc SSet (show C from a) (show C from b) (show C from c) (show C from e)).app d ⟨_, _, _⟩)

/-- Every original object retains the same label in every degree. -/
abbrev testCategory := category (V := Padded C) (fun (x : C) _ ↦ x)

/-- The original simplex is read at all restrictions, including the identity. -/
def embed : C ⟶ testCategory C where
  obj x := x
  map x y := (coordinates (x ⟶[SSet] y) _).symm (fun _ a ↦ some a)
  map_id x := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a; funext k θ
    exact congrArg some (ConcreteCategory.congr_hom ((eId SSet x).naturality θ).symm a)
  map_comp x y z := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a; funext k θ
    exact congrArg some (ConcreteCategory.congr_hom ((eComp SSet x y z).naturality θ).symm a)

/-- At the identity restriction, an old simplex still has its distinct `some` value. -/
theorem embed_injective (x y : C) : Function.Injective (((embed C).map x y).app d) := by
  intro a b h
  have eq := congrArg (fun k ↦ k d (𝟙 d)) h
  change some ((x ⟶[SSet] y).map (𝟙 d) a) = some ((x ⟶[SSet] y).map (𝟙 d) b) at eq
  rw [(x ⟶[SSet] y).map_id d] at eq
  exact Option.some.inj eq

/-- The probe is generating-injective over the point. Nonemptiness is needed only
for surjectivity onto its one object, not for the coordinate extension. -/
theorem test_toPoint_rlp (x : C) : generatingCofibrations.rlp
    (toCodiscrete (C := testCategory C) (fun _ ↦ (PUnit.unit : PUnit.{u+1}))) := by
  apply (rlp_generatingCofibrations_iff _).2
  refine ⟨fun ⟨⟩ ↦ ⟨x,rfl⟩, fun a b ↦ ?_⟩
  exact probe_toUnit_rlp (S := fun d ↦ (show Padded C d from a) ⟶ (show Padded C d from b)) (fun _ ↦ ⟨none⟩)

variable {C} {B : SCat.{u}}

/-- A mixed left map cannot identify two simplices in the same original Hom.
The lift need not act identically on objects away from the source. -/
theorem injective_of_left (G : C ⟶ B) (hG : generatingCofibrations.rlp.llp G) (x y : C)
    (d : SimplexCategoryᵒᵖ) : Function.Injective ((G.map x y).app d) := by
  let p : testCategory C ⟶ pointShape := toCodiscrete (fun _ ↦ PUnit.unit)
  let b : B ⟶ pointShape := toCodiscrete (fun _ ↦ PUnit.unit)
  let sq : CommSq (embed C) G p b := ⟨codiscrete_hom_ext rfl⟩
  obtain ⟨l⟩ := ((hG p (test_toPoint_rlp C x)).sq_hasLift sq).exists_lift
  have inj : Function.Injective (((G ≫ l.l).map x y).app d) := by rw [l.fac_left]; exact embed_injective C d x y
  exact fun _ _ eq ↦ inj (congrArg ((l.l.map (G.obj x) (G.obj y)).app d) eq)

/-- HTT A.3.2.5 for the simplicial mixed generating left class. -/
theorem mono_of_left (G : C ⟶ B) (hG : generatingCofibrations.rlp.llp G) (x y : C) : Mono (G.map x y) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d; exact (mono_iff_injective _).2 (injective_of_left G hG x y d)

/-- The universal property of the weakly saturated closure suffices: the mixed
left class is one of the closed classes in the intersection. This direction
requires neither cocompleteness nor a small-object factorization. -/
theorem mono_of_weakSaturation (G : C ⟶ B)
    (hG : ∀ W : MorphismProperty SCat.{u}, W.IsStableUnderCobaseChange →
      W.IsStableUnderTransfiniteComposition.{w} → W.IsStableUnderRetracts →
      IsStableUnderCoproducts.{w} W → generatingCofibrations ≤ W → W G)
    (x y : C) : Mono (G.map x y) :=
  mono_of_left G (hG _ inferInstance inferInstance inferInstance ⟨fun _ ↦ inferInstance⟩
    generatingCofibrations.le_llp_rlp) x y

/-- In particular the criterion applies after coproducts, pushouts, ordinal
composition and retracts of the mixed generators, without choosing any small-object cardinal. -/
theorem mono_of_cell_retract (G : C ⟶ B)
    (hG : (transfiniteCompositions.{w} (coproducts.{w} generatingCofibrations).pushouts).retracts G)
    (x y : C) : Mono (G.map x y) :=
  mono_of_left G (generatingCofibrations.retracts_transfiniteComposition_pushouts_coproducts_le_llp_rlp G hG) x y

/-- Under the generating-class identification, this tests the original model cofibration. -/
theorem mono_of_cofibration [ModelCategory SCat.{u}]
    (gen : generatingCofibrations.rlp = trivialFibrations SCat.{u})
    (G : C ⟶ B) [Cofibration G] (x y : C) : Mono (G.map x y) := by
  apply mono_of_left G _ x y; rw [gen, trivialFibrations_llp]; exact mem_cofibrations G

end
end LeanFormalizations.Quasicategories.HomMonicCofibrations
