module

public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall

/-!
# The generating lifting tests for small simplicial categories

In the proof of [HTT A.3.2.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3093-L3122),
one generator adds an object; the others attach a simplex to a prescribed hom. We identify
both lifting tests in the ordinary category of enriched functors, before imposing any model
structure on that category. The two marked objects may have the same image.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (toUnit_unique)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.SimplicialCategoryGenerators

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section

/-- A simplicial category with the given object set and terminal hom simplicial sets. -/
def unitHoms (A : Type u) : SCat.{u} :=
  @EnrichedCat.of SSet.{u} _ _ A
    { Hom := fun _ _ ↦ 𝟙_ SSet.{u}
      id := fun _ ↦ 𝟙 _
      comp := fun _ _ _ ↦ (λ_ _).hom
      id_comp := fun _ _ ↦ toUnit_unique _ _
      comp_id := fun _ _ ↦ toUnit_unique _ _
      assoc := fun _ _ _ _ ↦ toUnit_unique _ _ }

/-- The empty small simplicial category. -/
abbrev emptyShape := unitHoms PEmpty.{u+1}
/-- The one-object small simplicial category `[0]`, with only the unit in its hom. -/
abbrev pointShape := unitHoms PUnit.{u+1}

/-- The functor with empty source. -/
def fromEmpty (C : SCat.{u}) : emptyShape ⟶ C where
  obj a := nomatch a
  map a := nomatch a
  map_id a := nomatch a
  map_comp a := nomatch a

private theorem empty_ext {C : SCat.{u}} (F G : emptyShape ⟶ C) : F = G :=
  EnrichedFunctor.ext _ (fun a ↦ nomatch a) (fun a ↦ nomatch a)

/-- The enriched functor from `[0]` selecting an actual object. -/
def atObject {C : SCat.{u}} (x : C) : pointShape ⟶ C where
  obj _ := x
  map _ _ := eId SSet x
  map_id _ := Category.id_comp _
  map_comp _ _ _ := by
    change (λ_ (𝟙_ SSet.{u})).hom ≫ eId SSet x = (eId SSet x ⊗ₘ eId SSet x) ≫ eComp SSet x x x
    apply (cancel_epi (λ_ _).inv).mp
    rw [Iso.inv_hom_id_assoc, tensorHom_def'_assoc, ← leftUnitor_inv_naturality_assoc,
      e_id_comp, Category.comp_id]

private theorem point_eta {C : SCat.{u}} (F : pointShape ⟶ C) : F = atObject (F.obj PUnit.unit) := by
  refine EnrichedFunctor.ext _ (fun a ↦ by cases a; rfl) ?_
  rintro ⟨⟩ ⟨⟩
  change F.map PUnit.unit PUnit.unit ≫ 𝟙 _ = eId SSet (F.obj PUnit.unit)
  rw [Category.comp_id]
  have h := F.map_id PUnit.unit
  change 𝟙 _ ≫ _ = _ at h
  exact (Category.id_comp _).symm.trans h

/-- There is exactly one enriched functor from the empty shape. -/
def emptyIsInitial : IsInitial emptyShape.{u} :=
  IsInitial.ofUniqueHom fromEmpty (by intro C F; exact empty_ext _ _)

/-- A functor from `[0]` is classified by its image object with no further data. -/
def pointFunctorEquiv (C : SCat.{u}) : (pointShape ⟶ C) ≃ C where
  toFun F := F.obj PUnit.unit
  invFun := atObject
  left_inv F := by exact (point_eta F).symm
  right_inv _ := rfl

/-- The first generator detects surjectivity on objects, not just essential surjectivity. -/
theorem hasLiftingProperty_object_iff {C D : SCat.{u}} (P : C ⟶ D) :
    HasLiftingProperty (fromEmpty pointShape) P ↔ Function.Surjective P.obj := by
  constructor
  · intro h y
    let s : CommSq (fromEmpty C) (fromEmpty pointShape) P (atObject y) := ⟨empty_ext _ _⟩
    obtain ⟨d⟩ := (h.sq_hasLift s).exists_lift
    exact ⟨d.l.obj PUnit.unit, congrArg (fun k : pointShape ⟶ D ↦ k.obj PUnit.unit) d.fac_right⟩
  · intro h
    refine ⟨fun {a b} _ ↦ ?_⟩
    obtain ⟨x, hx⟩ := h (b.obj PUnit.unit)
    refine CommSq.HasLift.mk' ⟨atObject x, empty_ext _ _, ?_⟩
    exact (point_eta (atObject x ≫ P)).trans ((congrArg atObject hx).trans (point_eta b).symm)

private abbrev marked (K : SSet.{u}) {C : SCat.{u}} (x y : C) :=
  MarkedEnrichedFunctor (A := asSCat K) .source .target x y

private def pre {K L : SSet.{u}} (i : K ⟶ L) {C : SCat.{u}} {x y : C} (a : marked L x y) :
    marked K x y := ⟨walkingSimplicialArrow.map i ≫ a.val, a.property⟩

private def post {K : SSet.{u}} {C D : SCat.{u}} (P : C ⟶ D) {x y : C} (a : marked K x y) :
    marked K (P.obj x) (P.obj y) :=
  ⟨a.val ≫ P, congrArg P.obj a.property.1, congrArg P.obj a.property.2⟩

private theorem classify_post {K : SSet.{u}} {C D : SCat.{u}} (P : C ⟶ D) {x y : C}
    (a : marked K x y) :
    markedFunctorEquiv K _ _ (post P a) = markedFunctorEquiv K _ _ a ≫ P.map x y := by
  have h := homMap_comp (F := a.val) (G := P) (H := a.val ≫ P) (a := .source) (b := .target)
    rfl a.property.1 a.property.2 rfl rfl (congrArg P.obj a.property.1) (congrArg P.obj a.property.2)
  change homMap a.val a.property.1 a.property.2 ≫ (P.map x y ≫ 𝟙 _) = _ at h
  rw [Category.comp_id (P.map x y)] at h
  exact h.symm

private theorem classify_pre {K L : SSet.{u}} (i : K ⟶ L) {C : SCat.{u}} {x y : C}
    (a : marked L x y) : markedFunctorEquiv K _ _ (pre i a) = i ≫ markedFunctorEquiv L _ _ a :=
  markedFunctorEquiv_precomp i x y a

/-- Testing an enriched functor with the walking arrow on `i` tests each original hom map
with `i`. Both directions solve the given square, with the given object assignments. -/
theorem hasLiftingProperty_walkingArrow_iff {K L : SSet.{u}} (i : K ⟶ L) {C D : SCat.{u}} (P : C ⟶ D) :
    HasLiftingProperty (walkingSimplicialArrow.map i) P ↔
      ∀ x y : C, HasLiftingProperty i (P.map x y) := by
  constructor
  · intro h x y
    refine ⟨fun {f g} sq ↦ ?_⟩
    let a := (markedFunctorEquiv K x y).symm f
    let b := (markedFunctorEquiv L (P.obj x) (P.obj y)).symm g
    have e : post P a = pre i b := by
      apply (markedFunctorEquiv K _ _).injective
      rw [classify_post, classify_pre, show markedFunctorEquiv K _ _ a = f from Equiv.apply_symm_apply ..,
        show markedFunctorEquiv L _ _ b = g from Equiv.apply_symm_apply ..]
      exact sq.w
    let s : CommSq a.val (walkingSimplicialArrow.map i) P b.val := ⟨congrArg Subtype.val e⟩
    obtain ⟨d⟩ := (h.sq_hasLift s).exists_lift
    let l : marked L x y := ⟨d.l,
      (congrArg (fun H : asSCat K ⟶ C ↦ H.obj .source) d.fac_left).trans a.property.1,
      (congrArg (fun H : asSCat K ⟶ C ↦ H.obj .target) d.fac_left).trans a.property.2⟩
    have el : pre i l = a := Subtype.ext d.fac_left
    have er : post P l = b := Subtype.ext d.fac_right
    exact CommSq.HasLift.mk' ⟨markedFunctorEquiv L x y l,
      (classify_pre i l).symm.trans ((congrArg (markedFunctorEquiv K x y) el).trans (Equiv.apply_symm_apply ..)),
      (classify_post P l).symm.trans ((congrArg (markedFunctorEquiv L _ _) er).trans (Equiv.apply_symm_apply ..))⟩
  · intro h
    refine ⟨fun {f g} sq ↦ ?_⟩
    let x := f.obj .source
    let y := f.obj .target
    let a : marked K x y := ⟨f, rfl, rfl⟩
    let b : marked L (P.obj x) (P.obj y) := ⟨g,
      (congrArg (fun H : asSCat K ⟶ D ↦ H.obj .source) sq.w).symm,
      (congrArg (fun H : asSCat K ⟶ D ↦ H.obj .target) sq.w).symm⟩
    have e : post P a = pre i b := Subtype.ext sq.w
    let s : CommSq (markedFunctorEquiv K _ _ a) i (P.map x y) (markedFunctorEquiv L _ _ b) :=
      ⟨(classify_post P a).symm.trans ((congrArg (markedFunctorEquiv K _ _) e).trans (classify_pre i b))⟩
    obtain ⟨d⟩ := ((h x y).sq_hasLift s).exists_lift
    let l := (markedFunctorEquiv L x y).symm d.l
    have hl : markedFunctorEquiv L x y l = d.l := Equiv.apply_symm_apply ..
    refine CommSq.HasLift.mk' ⟨l.val, ?_, ?_⟩
    · apply congrArg Subtype.val (show pre i l = a from ?_)
      apply (markedFunctorEquiv K _ _).injective
      rw [classify_pre, hl]; exact d.fac_left
    · apply congrArg Subtype.val (show post P l = b from ?_)
      apply (markedFunctorEquiv L _ _).injective
      rw [classify_post, hl]; exact d.fac_right

/-- HTT A.3.2.4, `C₀` for simplicial enrichment: one object generator and all the
walking-arrow images of simplicial boundary inclusions, including `∂Δ[0] → Δ[0]`. -/
inductive generatingCofibrations : MorphismProperty SCat.{u} where
  | object : generatingCofibrations (fromEmpty pointShape)
  | boundary (n : ℕ) : generatingCofibrations (walkingSimplicialArrow.map ∂Δ[n].ι)

/-- The literal generator arrows form a small family even when the enrichment universe is large. -/
instance generatingCofibrations_isSmall : IsSmall.{0} generatingCofibrations.{u} := by
  let gen : Option ℕ → generatingCofibrations.{u}.toSet
    | none => ⟨Arrow.mk (fromEmpty pointShape), .object⟩
    | some n => ⟨Arrow.mk (walkingSimplicialArrow.map ∂Δ[n].ι), .boundary n⟩
  have surj : Function.Surjective gen := by
    rintro ⟨⟨_, _, _⟩, h⟩
    cases h with
    | object => exact ⟨none, rfl⟩
    | boundary n => exact ⟨some n, rfl⟩
  exact ⟨small_of_surjective surj⟩

/-- The injectives for the actual generating family have precisely the two indicated
properties, with no fibrancy of the hom spaces. -/
theorem rlp_generatingCofibrations_iff {C D : SCat.{u}} (P : C ⟶ D) :
    generatingCofibrations.rlp P ↔ Function.Surjective P.obj ∧
      ∀ x y : C, (monomorphisms SSet.{u}).rlp (P.map x y) := by
  constructor
  · intro h
    refine ⟨(hasLiftingProperty_object_iff P).1 (h _ .object), fun x y ↦ ?_⟩
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (hasLiftingProperty_walkingArrow_iff ∂Δ[n].ι P).1 (h _ (.boundary n)) x y
  · rintro ⟨h, k⟩ _ _ _ (⟨⟩ | ⟨n⟩)
    · exact (hasLiftingProperty_object_iff P).2 h
    · exact (hasLiftingProperty_walkingArrow_iff _ P).2 fun x y ↦
        k x y _ (monomorphisms.infer_property ∂Δ[n].ι)

/-- The hom maps in the recognition test are Kan fibrations, also when the target hom
spaces themselves are not Kan. -/
theorem fibration_map_of_rlp {C D : SCat.{u}} (P : C ⟶ D) (h : generatingCofibrations.rlp P)
    (x y : C) : HomotopicalAlgebra.Fibration (P.map x y) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  exact (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _)
    (((rlp_generatingCofibrations_iff P).1 h).2 x y)

/-- Every hom map of a `C₀`-injective enriched functor is already a simplicial homotopy
equivalence; no locally Kan hypothesis is needed. -/
theorem homotopyInverse_map_of_rlp {C D : SCat.{u}} (P : C ⟶ D) (h : generatingCofibrations.rlp P)
    (x y : C) : HasSimplicialHomotopyInverse (P.map x y) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (((rlp_generatingCofibrations_iff P).1 h).2 x y)

private theorem homotopy_mapπ₀ {X Y : SSet.{u}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    mapπ₀ f = mapπ₀ g := by
  funext c
  induction c using π₀.rec with
  | mk z =>
    have hz : π₀.mk ((ι₀ (X := X)).app _ z) = π₀.mk ((ι₁ (X := X)).app _ z) := by
      apply (SimplicialComponents.π₀ProdEquiv X Δ[1]).injective
      rw [SimplicialComponents.π₀ProdEquiv_mk, SimplicialComponents.π₀ProdEquiv_mk]
      refine Prod.ext rfl (π₀.sound (Edge.mk (stdSimplex.edge 1 0 1 (by decide)) ?_ ?_))
      · exact stdSimplex.obj₀Equiv.injective rfl
      · exact stdSimplex.obj₀Equiv.injective rfl
    have he : mapπ₀ (ι₀ ≫ H.h) (π₀.mk z) = mapπ₀ (ι₁ ≫ H.h) (π₀.mk z) :=
      congrArg (mapπ₀ H.h) hz
    simpa only [H.h₀, H.h₁] using he

private theorem bijective_mapπ₀ {X Y : SSet.{u}} {f : X ⟶ Y} (h : HasSimplicialHomotopyInverse f) :
    Function.Bijective (mapπ₀ f) := by
  obtain ⟨g, ⟨l⟩, ⟨r⟩⟩ := h
  have hl : Function.LeftInverse (mapπ₀ g) (mapπ₀ f) := fun x ↦ by
    simpa only [mapπ₀_comp_apply, mapπ₀_id_apply] using congrFun (homotopy_mapπ₀ l) x
  have hr : Function.RightInverse (mapπ₀ g) (mapπ₀ f) := fun y ↦ by
    simpa only [mapπ₀_comp_apply, mapπ₀_id_apply] using congrFun (homotopy_mapπ₀ r) y
  exact ⟨hl.injective, hr.surjective⟩

/-- Recognition condition (3) for the simplicial generators: object surjectivity and
homwise lifting give an equivalence on the actual component categories. -/
theorem componentFunctor_isEquivalence_of_rlp {C D : SCat.{u}} (P : C ⟶ D)
    (h : generatingCofibrations.rlp P) : (SimplicialComponents.componentFunctor P).IsEquivalence := by
  refine (SimplicialComponents.isEquivalence_iff P).2
    ⟨fun x y ↦ bijective_mapπ₀ (homotopyInverse_map_of_rlp P h x y), ⟨fun d ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := ((rlp_generatingCofibrations_iff P).1 h).1 (show D from d)
  exact ⟨SimplicialComponents.of x, ⟨eqToIso (congrArg SimplicialComponents.of hx)⟩⟩

end
end LeanFormalizations.Quasicategories.SimplicialCategoryGenerators
