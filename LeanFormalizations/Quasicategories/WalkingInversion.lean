module

public import LeanFormalizations.CategoryTheory.InversionPushout
public import LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
public import Mathlib.AlgebraicTopology.ModelCategory.Cylinder

/-!
# The three inversion tests for simplicial enrichment

[HTT A.3.2.11–14](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3259-L3308).
The strict interval has two objects and all homs the tensor unit. Restricting
strict inversion to fibrant targets or using derived inversion on arbitrary
marks gives equivalent tests. This compares the *formulations*: it does not
prove the Dwyer–Kan invertibility theorem or construct the ambient model.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra EnrichedCategory MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.WalkingInversion

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators SimplicialComponents
open LeanFormalizations.InversionPushout
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The original walking morphism, before adjoining an inverse. -/
abbrev ArrowShape := asSCat (𝟙_ SSet.{u})

/-- Two objects, including when marking an endomorphism, with the unit for every hom. -/
abbrev IsoShape := unitHoms (SimplicialWalkingArrow (𝟙_ SSet.{u}))

/-- Identity on the two labels; the reverse empty hom is sent into the unit. -/
def invert : ArrowShape.{u} ⟶ IsoShape where
  obj x := x
  map _ _ := toUnit _
  map_id _ := toUnit_unique ..
  map_comp _ _ _ := toUnit_unique ..

/-- Collapse the strict interval to the actual one-object category. -/
def contract : IsoShape.{u} ⟶ pointShape where
  obj _ := PUnit.unit
  map _ _ := 𝟙 _
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- Invertibility of the component of the specified forward generator. -/
def Mark {C : SCat.{u}} (f : ArrowShape ⟶ C) : Prop :=
  IsIso (homMk (x := f.obj .source) (y := f.obj .target) ((f.map .source .target).app _ PUnit.unit))

theorem mark_post {C D : SCat.{u}} (f : ArrowShape ⟶ C) (p : C ⟶ D) (h : Mark f) : Mark (f ≫ p) := by
  let e := homMk (x := f.obj .source) (y := f.obj .target) ((f.map .source .target).app _ PUnit.unit)
  let : IsIso e := h
  exact inferInstanceAs (IsIso ((componentFunctor p).map e))

/-- A generating-injective functor reflects the mark even if the two objects coincide.
This uses the ordinary equivalence induced on the component categories, not a chosen inverse vertex. -/
theorem mark_reflect {C D : SCat.{u}} (f : ArrowShape ⟶ C) (p : C ⟶ D)
    (hp : generatingCofibrations.rlp p) (h : Mark (f ≫ p)) : Mark f := by
  let e := homMk (x := f.obj .source) (y := f.obj .target) ((f.map .source .target).app _ PUnit.unit)
  let := componentFunctor_isEquivalence_of_rlp p hp
  let : IsIso ((componentFunctor p).map e) := h
  exact isIso_of_reflects_iso e (componentFunctor p)

theorem generating_rlp_contract : generatingCofibrations.rlp contract.{u} := by
  apply (rlp_generatingCofibrations_iff contract).2
  exact ⟨fun _ ↦ ⟨.source, Subsingleton.elim (α := PUnit) _ _⟩, fun _ _ ↦ rlp_of_isIso _ (𝟙 _)⟩

section Boundary
variable [HasBinaryCoproduct pointShape.{u} pointShape]

/-- The joint endpoint inclusion of the walking morphism, *before* interval replacement. -/
abbrev boundary : pointShape.{u} ⨿ pointShape ⟶ ArrowShape :=
  coprod.desc (atObject (C := ArrowShape) .source) (atObject (C := ArrowShape) .target)

/-- Against the joint boundary the two object lifts are already given. Lift the forward
hom over their prescribed images and use the marked walking-arrow equivalence. -/
theorem boundary_lifts {C D : SCat.{u}} (p : C ⟶ D)
    (hp : ∀ x y, (monomorphisms SSet.{u}).rlp (p.map x y)) : HasLiftingProperty boundary p := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let x := (coprod.inl ≫ a).obj PUnit.unit
  let y := (coprod.inr ≫ a).obj PUnit.unit
  have h₀ : (coprod.inl ≫ a) ≫ p = atObject (C := ArrowShape) .source ≫ b := by
    rw [Category.assoc, sq.w, ← Category.assoc, coprod.inl_desc]
  have h₁ : (coprod.inr ≫ a) ≫ p = atObject (C := ArrowShape) .target ≫ b := by
    rw [Category.assoc, sq.w, ← Category.assoc, coprod.inr_desc]
  let m : MarkedEnrichedFunctor (A := ArrowShape) .source .target (p.obj x) (p.obj y) :=
    ⟨b, (congrArg (fun F : pointShape ⟶ D ↦ F.obj PUnit.unit) h₀).symm,
      (congrArg (fun F : pointShape ⟶ D ↦ F.obj PUnit.unit) h₁).symm⟩
  let U := (𝟙_ SSet.{u})
  let T : U.Subcomplex := ⊥
  let w : CommSq (Subcomplex.isInitialBot.to _) T.ι (p.map x y) (markedFunctorEquiv U _ _ m) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let := hp x y T.ι (monomorphisms.infer_property T.ι)
  let l := (markedFunctorEquiv U x y).symm w.lift
  let post : MarkedEnrichedFunctor (A := ArrowShape) .source .target (p.obj x) (p.obj y) :=
    ⟨l.val ≫ p, congrArg p.obj l.property.1, congrArg p.obj l.property.2⟩
  refine CommSq.HasLift.mk' ⟨l.val, ?_, congrArg Subtype.val (show post = m from ?_)⟩
  · apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc]; exact (pointFunctorEquiv C).injective l.property.1
    · rw [← Category.assoc, coprod.inr_desc]; exact (pointFunctorEquiv C).injective l.property.2
  · apply (markedFunctorEquiv U _ _).injective
    have h := homMap_comp (F := l.val) (G := p) (H := post.val) rfl l.property.1 l.property.2 rfl rfl
      post.property.1 post.property.2
    have hl : homMap l.val l.property.1 l.property.2 = w.lift := (markedFunctorEquiv U x y).apply_symm_apply _
    change homMap post.val post.property.1 post.property.2 = _
    rw [← h, hl]; simpa only [homMap, eqToHom_refl, Category.comp_id] using w.fac_right

end Boundary

section Model
variable [ModelCategory SCat.{u}]

/-- The injectives for the printed generating family must be the trivial fibrations
of the supplied model. This is not a new model-category instance. -/
abbrev Generates := generatingCofibrations.rlp = trivialFibrations SCat.{u}

theorem point_cofibrant (gen : Generates.{u}) : IsCofibrant pointShape.{u} := by
  apply (isCofibrant_iff_of_isInitial (fromEmpty pointShape) emptyIsInitial).2
  rw [cofibration_iff, ← trivialFibrations_llp, ← gen]
  intro X Y p hp
  exact hp _ .object

theorem boundary_cofibration (gen : Generates.{u}) : Cofibration boundary.{u} := by
  rw [cofibration_iff, ← trivialFibrations_llp, ← gen]
  intro X Y p hp
  exact boundary_lifts p ((rlp_generatingCofibrations_iff p).1 hp).2

/-- The strict interval collapse is already a trivial fibration. -/
theorem contract_trivial (gen : Generates.{u}) : Fibration contract.{u} ∧ WeakEquivalence contract.{u} :=
  (mem_trivialFibrations_iff _).1 (gen ▸ generating_rlp_contract)

/-- In particular the actual target point inclusion used to start object-label
rectification is a cofibration. The same holds for the source point. -/
theorem endpoints_cofibration (gen : Generates.{u}) : Cofibration (atObject (C := ArrowShape.{u}) .source) ∧
    Cofibration (atObject (C := ArrowShape.{u}) .target) := by
  let := point_cofibrant gen
  let := boundary_cofibration gen
  constructor
  · rw [← show coprod.inl ≫ boundary.{u} = atObject (C := ArrowShape) .source from coprod.inl_desc ..]; infer_instance
  · rw [← show coprod.inr ≫ boundary.{u} = atObject (C := ArrowShape) .target from coprod.inr_desc ..]; infer_instance

/-- The chosen factorization is a good cylinder on the point, with its *original*
endpoint inclusions and with contraction through the strict walking equivalence. -/
def replacedCylinder (gen : Generates.{u}) {E : SCat.{u}} (j : ArrowShape ⟶ E) [Cofibration j]
    (w : E ⟶ IsoShape) [WeakEquivalence w] (_fac : j ≫ w = invert) : Cylinder pointShape.{u} := by
  have := (contract_trivial gen).2
  refine { I := E, i₀ := atObject (C := ArrowShape) .source ≫ j, i₁ := atObject (C := ArrowShape) .target ≫ j,
           π := w ≫ contract, i₀_π := ?_, i₁_π := ?_ }
  all_goals apply (pointFunctorEquiv pointShape).injective; exact Subsingleton.elim (α := PUnit) _ _

theorem replacedCylinder_good (gen : Generates.{u}) {E : SCat.{u}} (j : ArrowShape ⟶ E) [Cofibration j]
    (w : E ⟶ IsoShape) [WeakEquivalence w] (fac : j ≫ w = invert) : (replacedCylinder gen j w fac).IsGood := by
  let := boundary_cofibration gen
  constructor
  rw [show (replacedCylinder gen j w fac).i = boundary ≫ j from by
    apply coprod.hom_ext <;> simp [Precylinder.i, boundary, replacedCylinder]]
  infer_instance

/-- Both sections of the chosen cylinder still hit the original endpoints under `w`. -/
theorem replacedCylinder_labels (gen : Generates.{u}) {E : SCat.{u}} (j : ArrowShape ⟶ E) [Cofibration j]
    (w : E ⟶ IsoShape) [WeakEquivalence w] (fac : j ≫ w = invert) :
    (replacedCylinder gen j w fac).i₀ ≫ w = atObject (C := IsoShape) .source ∧
    (replacedCylinder gen j w fac).i₁ ≫ w = atObject (C := IsoShape) .target := by
  constructor <;> change (atObject _ ≫ j) ≫ w = _ <;> rw [Category.assoc, fac] <;>
    exact (pointFunctorEquiv IsoShape).injective rfl

/-- An invertible marked forward map can equally be specified by its actual vertex,
including when its two object labels are equal. -/
theorem all_iff_vertices {E : SCat.{u}} (j : ArrowShape ⟶ E) : AllTest j Mark ↔
    ∀ (C : SCat.{u}) (x y : C) (e : (x ⟶[SSet] y) _⦋0⦌), IsIso (homMk e) →
      WeakEquivalence (pushout.inl ((markedFunctorEquiv (𝟙_ SSet) x y).symm (SSet.const e)).val j) := by
  constructor
  · intro h C x y e he
    let m := (markedFunctorEquiv (𝟙_ SSet) x y).symm (SSet.const e)
    apply h m.val
    have hmark {x y : C} (F : MarkedEnrichedFunctor (A := ArrowShape) .source .target x y)
        (v : (x ⟶[SSet] y) _⦋0⦌) (hv : markedFunctorEquiv (𝟙_ SSet) x y F = SSet.const v)
        (hi : IsIso (homMk v)) : Mark F.val := by
      obtain ⟨f, hx, hy⟩ := F
      subst x; subst y
      change f.map .source .target ≫ 𝟙 _ = SSet.const v at hv
      rw [Category.comp_id] at hv
      have e₀ : (f.map .source .target).app _ PUnit.unit = v := by
        rw [hv]; exact (SSet.unitHomEquiv _).apply_symm_apply v
      unfold Mark; rw [e₀]; exact hi
    exact hmark m e (Equiv.apply_symm_apply ..) he
  · intro h C f hf
    let x := f.obj .source
    let y := f.obj .target
    let m : MarkedEnrichedFunctor (A := ArrowShape) .source .target x y := ⟨f,rfl,rfl⟩
    let e := (f.map .source .target).app (op ⦋0⦌) PUnit.unit
    have eq : markedFunctorEquiv (𝟙_ SSet) x y m = SSet.const e := by
      change f.map .source .target ≫ 𝟙 _ = _
      exact (Category.comp_id _).trans ((SSet.unitHomEquiv _).symm_apply_apply (f.map .source .target)).symm
    have original := congrArg Subtype.val ((markedFunctorEquiv (𝟙_ SSet) x y).symm_apply_eq.mpr eq.symm)
    have out := h C x y e hf
    rw [original] at out
    exact out

/-- The printed strict inversion test can be checked at fibrant targets. -/
theorem strict_iff_fibrant : CofTest invert.{u} Mark ↔ FibrantTest invert Mark :=
  cof_iff_fibrant invert _ (fun f m h ↦ mark_post f m h)

/-- On a supplied left proper model with the stated generating injectives, strict
inversion on cofibrational marks is equivalent to derived inversion on *all* marks. -/
theorem strict_iff_derived [(weakEquivalences SCat.{u}).IsStableUnderCobaseChangeAgainst (cofibrations SCat.{u})]
    (gen : Generates.{u}) {E : SCat.{u}} (j : ArrowShape ⟶ E) [Cofibration j] (w : E ⟶ IsoShape) [WeakEquivalence w]
    (fac : j ≫ w = invert) : CofTest invert Mark ↔ AllTest j Mark := by
  apply cof_iff_all j w fac
  intro X Y f m _ _
  have hm : generatingCofibrations.rlp m := gen.symm ▸ mem_trivialFibrations m
  exact mark_reflect f m hm

/-- The model factorization axiom provides a replacement; neither a preselected
interval nor one of the inversion tests is assumed here. -/
theorem exists_interval [(weakEquivalences SCat.{u}).IsStableUnderCobaseChangeAgainst (cofibrations SCat.{u})]
    (gen : Generates.{u}) : ∃ (E : SCat.{u}) (j : ArrowShape ⟶ E) (w : E ⟶ IsoShape),
      j ≫ w = invert ∧ Cofibration j ∧ WeakEquivalence w ∧ WeakEquivalence (w ≫ contract) ∧
      (FibrantTest invert Mark ↔ AllTest j Mark) := by
  let R := factorizationData (cofibrations SCat.{u}) (trivialFibrations SCat.{u}) invert
  let : Cofibration R.i := (cofibration_iff _).2 R.hi
  let : WeakEquivalence R.p := (weakEquivalence_iff _).2 R.hp.2
  let := (contract_trivial gen).2
  exact ⟨R.Z, R.i, R.p, R.fac, inferInstance, inferInstance, inferInstance,
    strict_iff_fibrant.symm.trans (strict_iff_derived gen R.i R.p R.fac)⟩

end Model
end
end LeanFormalizations.Quasicategories.WalkingInversion
