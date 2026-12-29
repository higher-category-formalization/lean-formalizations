module

public import LeanFormalizations.CategoryTheory.RelativeIntervalFactorModel
public import LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts

/-!
# Object intervals under the old simplicial category and over the base

A vertical equivalence supplies a walking-arrow functor whose *entire* image
in the base is the constant functor. With the model and derived-inversion
hypotheses of [HTT A.3.2.14–15](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3292-L3324),
realize its interval by lifting against the inversion pushout. This module does
not install a model structure on simplicial categories or assert invertibility.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra EnrichedCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped Simplicial

universe u w

namespace LeanFormalizations.Quasicategories.EnrichedObjectInterval

open RightMappingComparison SimplicialCategoryGenerators SimplicialWalkingArrow SimplicialComponents
open LeanFormalizations.RelativeInterval
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The walking arrow for a single enriched morphism. -/
abbrev W := asSCat (𝟙_ SSet.{u})

/-- The unique collapse to the enriched point. -/
def collapse (X : SCat.{u}) : X ⟶ pointShape where
  obj _ := PUnit.unit
  map _ _ := toUnit _
  map_id _ := toUnit_unique ..
  map_comp _ _ _ := toUnit_unique ..

theorem toPoint_ext {X : SCat.{u}} (F G : X ⟶ pointShape) : F = G := by
  refine EnrichedFunctor.ext SSet.{u} (F := F) (G := G) (fun _ ↦ Subsingleton.elim (α := PUnit) _ _) ?_
  intro x y; exact toUnit_unique ..

/-- Classify the specified vertex with its two specified objects. -/
def marked {X : SCat.{u}} {x y : X} (e : (x ⟶[SSet] y) _⦋0⦌) :=
  (markedFunctorEquiv (𝟙_ SSet) x y).symm (SSet.const e)

/-- The actual enriched functor on the walking arrow. -/
abbrev edge {X : SCat.{u}} {x y : X} (e : (x ⟶[SSet] y) _⦋0⦌) : W ⟶ X := (marked e).val

@[simp] theorem source_edge {X : SCat.{u}} {x y : X} (e : (x ⟶[SSet] y) _⦋0⦌) :
    atObject (C := W) .source ≫ edge e = atObject x :=
  (pointFunctorEquiv X).injective (marked e).property.1

@[simp] theorem target_edge {X : SCat.{u}} {x y : X} (e : (x ⟶[SSet] y) _⦋0⦌) :
    atObject (C := W) .target ≫ edge e = atObject y :=
  (pointFunctorEquiv X).injective (marked e).property.2

/-- Strict constancy of the projected walking arrow is equivalent to the transported
forward vertex being the identity, not just to its endpoints coinciding. -/
theorem vertical_edge_iff {X D : SCat.{u}} (p : X ⟶ D) {x y : X} (e : (x ⟶[SSet] y) _⦋0⦌)
    (b : D) (hx : p.obj x = b) (hy : p.obj y = b) :
    edge e ≫ p = collapse W ≫ atObject b ↔ (homMap p hx hy).app _ e = (eId SSet b).app _ PUnit.unit := by
  let m := marked e
  let post : MarkedEnrichedFunctor (A := W) .source .target b b :=
    ⟨edge e ≫ p, (congrArg p.obj m.property.1).trans hx, (congrArg p.obj m.property.2).trans hy⟩
  let c : MarkedEnrichedFunctor (A := W) .source .target b b := ⟨collapse W ≫ atObject b, rfl, rfl⟩
  have hcomp := homMap_comp (F := edge e) (G := p) (H := post.val)
    (a := .source) (b := .target) rfl m.property.1 m.property.2 hx hy post.property.1 post.property.2
  have hm : homMap m.val m.property.1 m.property.2 = SSet.const e :=
    (markedFunctorEquiv _ x y).apply_symm_apply _
  have hpost : markedFunctorEquiv _ b b post = SSet.const ((homMap p hx hy).app _ e) := by
    change homMap post.val post.property.1 post.property.2 = _
    rw [← hcomp, hm, SSet.const_comp]
  have hc : (SSet.const (X := 𝟙_ SSet.{u}) (PUnit.unit : (𝟙_ SSet.{u}) _⦋0⦌)) = toUnit _ := toUnit_unique ..
  have hconst : markedFunctorEquiv _ b b c = SSet.const ((eId SSet b).app _ PUnit.unit) := by
    rw [← SSet.const_comp (X := 𝟙_ SSet.{u}) PUnit.unit (eId SSet b), hc]
    change (toUnit _ ≫ eId SSet b) ≫ 𝟙 _ = _
    rw [Category.comp_id]; rfl
  change post.val = c.val ↔ _
  rw [← Subtype.ext_iff, ← (markedFunctorEquiv _ b b).injective.eq_iff, hpost, hconst]
  exact (SSet.unitHomEquiv (b ⟶[SSet] b)).symm.injective.eq_iff

/-- The two point inclusions into the chosen interval and its actual contraction. -/
def interval {E : SCat.{u}} (j : W ⟶ E) : Precylinder pointShape where
  I := E
  i₀ := atObject (C := W) .source ≫ j
  i₁ := atObject (C := W) .target ≫ j
  π := collapse E
  i₀_π := toPoint_ext _ _
  i₁_π := toPoint_ext _ _

variable [ModelCategory SCat.{u}]

/-- The derived-inversion input of HTT A.3.2.14 for this interval: adjoining an
inverse to an equivalence vertex gives a weak equivalence on the actual pushout leg. -/
def InvertsEquivalences {E : SCat.{u}} (j : W ⟶ E) : Prop :=
  ∀ {X : SCat.{u}} {x y : X} (e : (x ⟶[SSet] y) _⦋0⦌), IsIso (homMk e) → WeakEquivalence (pushout.inl (edge e) j)

/-- The interval realization of a strict vertical equivalence. The resulting functor
extends the whole arrow and is constant over the specified base object. -/
def verticalInterval {E X D : SCat.{u}} (j : W ⟶ E) [Cofibration j] (inv : InvertsEquivalences j)
    (p : X ⟶ D) [Fibration p] {x y : X} (e : (x ⟶[SSet] y) _⦋0⦌) [IsIso (homMk e)]
    (b : D) (hx : p.obj x = b) (hy : p.obj y = b)
    (he : (homMap p hx hy).app _ e = (eId SSet b).app _ PUnit.unit) :
    { h : E ⟶ X // j ≫ h = edge e ∧ h ≫ p = collapse E ≫ atObject b } := by
  let := inv e inferInstance
  apply realize j (collapse E) p (edge e) (atObject b)
  rw [(vertical_edge_iff p e b hx hy).2 he, ← Category.assoc, toPoint_ext (j ≫ collapse E) (collapse W)]

/-- Change all the new object values from `y i` to `x i` under `A` and over `D`.
The fibration here is the *target-side model fibration* in the factored lifting problem,
not a map asserted to be a model fibration just because it is locally fibrational. -/
theorem rectifyLabels {I : Type w} [HasCoproductsOfShape I SCat.{u}] {A B X D E : SCat.{u}}
    (j : W ⟶ E) [Cofibration j] [WeakEquivalence (collapse E)]
    [Cofibration (atObject (C := W) .target)] (inv : InvertsEquivalences j)
    (x y : I → X) (e : ∀ i, (x i ⟶[SSet] y i) _⦋0⦌) [∀ i, IsIso (homMk (e i))]
    (p : X ⟶ D) [Fibration p] (b : I → D) (hx : ∀ i, p.obj (x i) = b i) (hy : ∀ i, p.obj (y i) = b i)
    (he : ∀ i, (homMap p (hx i) (hy i)).app _ (e i) = (eId SSet (b i)).app _ PUnit.unit)
    (k : adjoin A (fun _ : I ↦ pointShape) ⟶ B) [Cofibration k] (d : B ⟶ D) (g : B ⟶ X) (wg : g ≫ p = d)
    (start : ∀ i, slot A _ i ≫ k ≫ g = atObject (y i)) :
    ∃ g' : B ⟶ X, coprod.inl ≫ k ≫ g' = coprod.inl ≫ k ≫ g ∧
      (∀ i, slot A _ i ≫ k ≫ g' = atObject (x i)) ∧ g' ≫ p = d ∧
      Nonempty (RelativeHomotopy (coprod.inl ≫ k) p d g g') := by
  let T := interval j
  let H i := verticalInterval j inv p (e i) (b i) (hx i) (hy i) (he i)
  have rend (i : I) : T.i₁ ≫ (H i).val = atObject (y i) := by
    change (atObject (C := W) .target ≫ j) ≫ _ = _
    rw [Category.assoc, (H i).property.1, target_edge]
  have lend (i : I) : T.i₀ ≫ (H i).val = atObject (x i) := by
    change (atObject (C := W) .source ≫ j) ≫ _ = _
    rw [Category.assoc, (H i).property.1, source_edge]
  let : Cofibration T.i₁ := inferInstanceAs (Cofibration (atObject (C := W) .target ≫ j))
  let : WeakEquivalence T.i₁ := weakEquivalence_of_postcomp_of_fac (toPoint_ext (T.i₁ ≫ collapse E) (𝟙 pointShape))
  have low (i : I) : atObject (b i) = slot A _ i ≫ k ≫ d := by
    have h := congrArg (· ≫ p) (start i)
    simp only [Category.assoc, wg] at h
    exact ((pointFunctorEquiv D).injective (hy i).symm : atObject (b i) = atObject (y i) ≫ p) |>.trans h.symm
  obtain ⟨g', old, ends, lower, H'⟩ := rectifyFamily (fun _ : I ↦ T) k p d g wg (fun i ↦ (H i).val)
    (fun i ↦ (rend i).trans (start i).symm) (fun i ↦ (H i).property.2.trans (congrArg (collapse E ≫ ·) (low i)))
  exact ⟨g', old, fun i ↦ (ends i).trans (lend i), lower, H'⟩

end
end LeanFormalizations.Quasicategories.EnrichedObjectInterval
