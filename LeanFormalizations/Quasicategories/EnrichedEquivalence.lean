module

public import Mathlib.CategoryTheory.Enriched.HomCongr
public import Mathlib.CategoryTheory.Equivalence

/-!
# Equivalence of enriched categories

The criterion following HTT Remark 1.2.10.2 applies to the enriched
homotopy category. Here we prove the criterion over any monoidal base.
Naturality of the unit and counit is imposed on the entire hom objects.
This matters when taking maps out of the tensor unit is not faithful.
-/

@[expose] public section

open CategoryTheory MonoidalCategory EnrichedCategory

universe w v u t

namespace LeanFormalizations.Quasicategories.EnrichedEquivalence

noncomputable section

variable (V : Type w) [Category.{v} V] [MonoidalCategory V]

section Transport

variable {A : Type u} [Category* A] [EnrichedOrdinaryCategory V A]

private theorem precomp {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    eHomEquiv V g ≫ eHomWhiskerRight V f z = eHomEquiv V (f ≫ g) := by
  rw [eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc]

private theorem postcomp {x y z : A} (f : x ⟶ y) (g : y ⟶ z) :
    eHomEquiv V f ≫ eHomWhiskerLeft V x g = eHomEquiv V (f ≫ g) := by
  rw [eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]

/-- Conjugating by an isomorphism preserves the enriched identity. -/
theorem congr_id {x x' : A} (a : x ≅ x') :
    eId V x ≫ (Iso.eHomCongr V a a).hom = eId V x' := by
  rw [Iso.eHomCongr_hom, ← eHomEquiv_id, ← Category.assoc, precomp, postcomp,
    Category.comp_id, Iso.inv_hom_id, eHomEquiv_id]

/-- Conjugation commutes with composition on the whole tensor of hom objects. -/
theorem congr_comp {x y z x' y' z' : A} (a : x ≅ x') (b : y ≅ y') (c : z ≅ z') :
    eComp V x y z ≫ (Iso.eHomCongr V a c).hom =
      ((Iso.eHomCongr V a b).hom ⊗ₘ (Iso.eHomCongr V b c).hom) ≫ eComp V x' y' z' := by
  rw [Iso.eHomCongr_hom, Iso.eHomCongr_hom, Iso.eHomCongr_hom, tensorHom_def_assoc,
    comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    ← eComp_eHomWhiskerLeft, eHom_whisker_cancel_assoc, ← eComp_eHomWhiskerRight_assoc]

end Transport

variable {V} {C : Type u} [EnrichedCategory V C] {D : Type t} [EnrichedCategory V D]
  (F : EnrichedFunctor V C D)

private theorem map_precomp {x y : ForgetEnrichment V C} (f : x ⟶ y)
    (z : ForgetEnrichment V C) :
    eHomWhiskerRight V f z ≫ F.map x z =
      F.map y z ≫ eHomWhiskerRight V (F.forget.map f) (F.forget.obj z) := by
  unfold eHomWhiskerRight
  erw [Category.assoc, Category.assoc, F.map_comp, whiskerRight_comp_tensorHom_assoc,
    leftUnitor_inv_comp_tensorHom_assoc]
  rfl

private theorem map_postcomp (x : ForgetEnrichment V C)
    {y z : ForgetEnrichment V C} (g : y ⟶ z) :
    eHomWhiskerLeft V x g ≫ F.map x z =
      F.map x y ≫ eHomWhiskerLeft V (F.forget.obj x) (F.forget.map g) := by
  unfold eHomWhiskerLeft
  erw [Category.assoc, Category.assoc, F.map_comp, whiskerLeft_comp_tensorHom_assoc,
    rightUnitor_inv_comp_tensorHom_assoc]
  rfl

/-- A V-functor intertwines conjugation with conjugation by its underlying isomorphisms. -/
theorem map_congr {x y x' y' : ForgetEnrichment V C} (a : x ≅ x') (b : y ≅ y') :
    (Iso.eHomCongr V a b).hom ≫ F.map x' y' =
      F.map x y ≫ (Iso.eHomCongr V (F.forget.mapIso a) (F.forget.mapIso b)).hom := by
  erw [Iso.eHomCongr_hom, Category.assoc, map_postcomp, ← Category.assoc, map_precomp,
    Category.assoc]
  rfl

/-- Full faithfulness in the enriched sense. -/
def FullyFaithful : Prop := ∀ x y : C, IsIso (F.map x y)

/-- The induced isomorphism on hom objects. -/
def homIso (h : FullyFaithful F) (x y : C) :
    (x ⟶[V] y) ≅ (F.obj x ⟶[V] F.obj y) :=
  @asIso _ _ _ _ (F.map x y) (h x y)

/-- Inverting hom objects gives actual lifts of every underlying arrow. -/
def forgetFullyFaithful (h : FullyFaithful F) : F.forget.FullyFaithful where
  preimage {x y} f := ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫
    (homIso F h x y).inv)
  map_preimage {x y} f := by
    change (ForgetEnrichment.homTo V f ≫ (homIso F h x y).inv) ≫
      (homIso F h x y).hom = ForgetEnrichment.homTo V f
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  preimage_map {x y} f := by
    change (ForgetEnrichment.homTo V f ≫ (homIso F h x y).hom) ≫
      (homIso F h x y).inv = ForgetEnrichment.homTo V f
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An isomorphism from the identity to an enriched endofunctor.
The naturality square lives in V, before taking maps from its unit. -/
structure IsoFromId (T : EnrichedFunctor V C C) where
  app : ∀ x : ForgetEnrichment V C, x ≅ T.forget.obj x
  naturality : ∀ x y : ForgetEnrichment V C,
    eHomWhiskerLeft V x (app y).hom =
      T.map x y ≫ eHomWhiskerRight V (app x).hom (T.forget.obj y)

/-- The naturality square for an isomorphism is equivalent to conjugation of hom objects. -/
theorem naturality_iff (T : EnrichedFunctor V C C)
    (a : ∀ x : ForgetEnrichment V C, x ≅ T.forget.obj x) (x y : ForgetEnrichment V C) :
    eHomWhiskerLeft V x (a y).hom =
        T.map x y ≫ eHomWhiskerRight V (a x).hom (T.forget.obj y) ↔
      T.map x y = (Iso.eHomCongr V (a x) (a y)).hom := by
  rw [Iso.eHomCongr_hom, ← eHom_whisker_exchange]
  constructor
  · intro h
    erw [h, Category.assoc, ← eHomWhiskerRight_comp, Iso.inv_hom_id,
      eHomWhiskerRight_id, Category.comp_id]
  · intro h
    erw [h, Category.assoc, ← eHomWhiskerRight_comp, Iso.hom_inv_id,
      eHomWhiskerRight_id, Category.comp_id]

/-- Inverting all components gives enriched naturality in the reverse direction. -/
theorem IsoFromId.inv_naturality {T : EnrichedFunctor V C C} (a : IsoFromId T)
    (x y : ForgetEnrichment V C) :
    T.map x y ≫ eHomWhiskerLeft V (T.forget.obj x) (a.app y).inv =
      eHomWhiskerRight V (a.app x).inv y := by
  erw [(naturality_iff T a.app x y).mp (a.naturality x y), Iso.eHomCongr_hom,
    Category.assoc, ← eHomWhiskerLeft_comp, Iso.hom_inv_id,
    eHomWhiskerLeft_id, Category.comp_id]

/-- A single enriched quasi-inverse with both comparison isomorphisms. -/
def IsEquivalence : Prop :=
  ∃ G : EnrichedFunctor V D C, Nonempty (IsoFromId (F.comp V G)) ∧
    Nonempty (IsoFromId (G.comp V F))

omit [MonoidalCategory V] in
private theorem iso_first {a b c d : V} (f : a ⟶ b) (g : b ⟶ c) (k : c ⟶ d)
    [IsIso (f ≫ g)] [IsIso (g ≫ k)] : IsIso f := by
  have : Mono g := mono_of_mono g k
  have : IsSplitEpi g :=
    IsSplitEpi.mk' ⟨inv (f ≫ g) ≫ f, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have := isIso_of_mono_of_isSplitEpi g
  exact IsIso.of_isIso_comp_right f g

theorem IsoFromId.fullyFaithful {T : EnrichedFunctor V C C} (a : IsoFromId T) :
    FullyFaithful T := by
  intro x y
  rw [(naturality_iff T a.app x y).mp (a.naturality x y)]
  exact Iso.isIso_hom _

section Inverse

variable (h : FullyFaithful F) (r : D → C)
  (e : ∀ d : ForgetEnrichment V D, d ≅ F.forget.obj (r d))

/-- The hom map of the inverse, for fixed representatives of target objects. -/
def inverseHom (x y : D) : (x ⟶[V] y) ⟶ (r x ⟶[V] r y) :=
  (Iso.eHomCongr V (e x) (e y)).hom ≫ (homIso F h (r x) (r y)).inv

theorem inverseHom_map (x y : D) :
    inverseHom F h r e x y ≫ F.map (r x) (r y) =
      (Iso.eHomCongr V (e x) (e y)).hom := by
  unfold inverseHom
  erw [Category.assoc, Iso.inv_hom_id (homIso F h (r x) (r y)), Category.comp_id]

/-- Transport each hom object along the chosen representatives and then
invert the enriched hom map. -/
def inverse : EnrichedFunctor V D C where
  obj := r
  map := inverseHom F h r e
  map_id x := by
    apply (cancel_mono (homIso F h (r x) (r x)).hom).mp
    erw [Category.assoc, inverseHom_map, congr_id V (e x), F.map_id]
    rfl
  map_comp x y z := by
    apply (cancel_mono (homIso F h (r x) (r z)).hom).mp
    erw [Category.assoc, inverseHom_map, Category.assoc, F.map_comp,
      tensorHom_comp_tensorHom_assoc, inverseHom_map, inverseHom_map]
    exact congr_comp V (e x) (e y) (e z)

end Inverse

/-- Given full faithfulness and essential surjectivity, choose representatives,
then lift the comparison on their images to the other enriched comparison. -/
theorem of_fullyFaithful_essSurj (h : FullyFaithful F) (s : F.forget.EssSurj) :
    IsEquivalence F := by
  let r : D → C := fun d => F.forget.objPreimage d
  let e : ∀ d : ForgetEnrichment V D, d ≅ F.forget.obj (r d) :=
    fun d => (F.forget.objObjPreimageIso d).symm
  let G := inverse F h r e
  let a : ∀ x : ForgetEnrichment V C, x ≅ (F.comp V G).forget.obj x :=
    fun x => (forgetFullyFaithful F h).preimageIso (e (F.obj x))
  refine ⟨G, ⟨⟨a, ?_⟩⟩, ⟨⟨e, ?_⟩⟩⟩
  · intro x y
    apply (naturality_iff (F.comp V G) a x y).mpr
    have ha (z : ForgetEnrichment V C) : F.forget.mapIso (a z) = e (F.obj z) := by
      ext
      exact (forgetFullyFaithful F h).map_preimage _
    apply (cancel_mono (homIso F h (r (F.obj x)) (r (F.obj y))).hom).mp
    change (F.map x y ≫ inverseHom F h r e (F.obj x) (F.obj y)) ≫
      F.map (r (F.obj x)) (r (F.obj y)) = _
    erw [Category.assoc, inverseHom_map, map_congr F (a x) (a y), ha, ha]
    rfl
  · intro x y
    exact (naturality_iff (G.comp V F) e x y).mpr (inverseHom_map F h r e x y)

/-- The enriched equivalence criterion following HTT Remark 1.2.10.2.
The second condition is essential surjectivity in the ordinary underlying category. -/
theorem isEquivalence_iff :
    IsEquivalence F ↔ FullyFaithful F ∧ F.forget.EssSurj := by
  refine ⟨?_, fun h => of_fullyFaithful_essSurj F h.1 h.2⟩
  rintro ⟨G, ⟨a⟩, ⟨b⟩⟩
  refine ⟨?_, ⟨fun d => ⟨G.obj d, ⟨(b.app d).symm⟩⟩⟩⟩
  intro x y
  have : IsIso (F.map x y ≫ G.map (F.obj x) (F.obj y)) := a.fullyFaithful x y
  have : IsIso (G.map (F.obj x) (F.obj y) ≫ F.map (G.obj (F.obj x)) (G.obj (F.obj y))) :=
    b.fullyFaithful (F.obj x) (F.obj y)
  exact iso_first (F.map x y) (G.map (F.obj x) (F.obj y))
    (F.map (G.obj (F.obj x)) (G.obj (F.obj y)))

/-- Forgetting the enrichment takes genuine enriched equivalences to ordinary equivalences. -/
theorem IsEquivalence.forget {F : EnrichedFunctor V C D} (h : IsEquivalence F) :
    F.forget.IsEquivalence := by
  obtain ⟨hf, hs⟩ := (isEquivalence_iff F).mp h
  exact ⟨(forgetFullyFaithful F hf).faithful, (forgetFullyFaithful F hf).full, hs⟩

end

end LeanFormalizations.Quasicategories.EnrichedEquivalence
