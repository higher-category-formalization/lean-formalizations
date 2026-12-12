module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryEquivalence

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The 2-functor induced by a cosmological functor

Apply the monoidal homotopy category functor to an enriched functor. The
action on 1-cells is the original underlying functor, and the local actions
are the induced functors on the homotopy categories of the simplicial homs.

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 10.3.1 states that
a cosmological biequivalence induces a biequivalence of homotopy 2-categories.

The endpoint transport in `mapHom_hComp` adapts Mathlib's
[`CatEnrichedOrdinary.hComp_assoc`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L302-L313)
by Mario Carneiro and Emily Riehl. Copyright (c) 2025 Mario Carneiro.
All rights reserved. The adapted portion is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are
licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched SimplicialCategory
open scoped Simplicial

universe v u w

namespace LeanFormalizations

open InfinityCosmos

noncomputable section

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]

namespace InfinityCosmos.HomotopyTwoCategory

variable (F : EnrichedFunctor SSet.{v} C D) {X Y Z : C}

/-- Change enrichment along the monoidal homotopy category functor. -/
def changeEnrichment :
    EnrichedFunctor Cat (TransportEnrichment SSet.hoFunctor.{v} C)
      (TransportEnrichment SSet.hoFunctor.{v} D) where
  obj X := F.obj X
  map X Y := SSet.hoFunctor.map (F.map X Y)
  map_id X := by
    erw [TransportEnrichment.eId_eq, Category.assoc,
      ← Functor.map_comp, F.map_id]
    rfl
  map_comp X Y Z := by
    erw [TransportEnrichment.eComp_eq, TransportEnrichment.eComp_eq (C := D) SSet.hoFunctor,
      Category.assoc,
      ← Functor.map_comp, F.map_comp, Functor.map_comp, Functor.LaxMonoidal.μ_natural_assoc]

/-- The homotopy category action on vertices agrees with the action of
the underlying ordinary functor on morphisms. -/
theorem homFunctor_obj_map (f : of X ⟶ of Y) :
    (homFunctor (F.obj X) (F.obj Y)).obj (ofHom ((underlyingFunctor F).map f)) =
      (SSet.mapHomotopyCategory (F.map X Y)).obj ((homFunctor X Y).obj f) := by
  have h : eHomEquiv SSet.{v} ((underlyingFunctor F).map f) =
      eHomEquiv SSet.{v} (show X ⟶ Y from f) ≫ F.map X Y := by
    change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm _) = _
    exact Equiv.apply_symm_apply _ _
  exact congrArg (fun a ↦ SSet.HomotopyCategory.mk ((sHom (F.obj X) (F.obj Y)).unitHomEquiv a)) h

/-- The local action, with the original 1-cells as objects. The two casts
identify the endpoints of the induced homotopy category map. -/
def mapHom (X Y : C) : (of X ⟶ of Y) ⥤ (of (F.obj X) ⟶ of (F.obj Y)) where
  obj f := ofHom ((underlyingFunctor F).map f)
  map {f g} α := twoCellEquiv.symm (eqToHom (homFunctor_obj_map F f) ≫
    (SSet.mapHomotopyCategory (F.map X Y)).map (twoCellEquiv α) ≫
      eqToHom (homFunctor_obj_map F g).symm)
  map_id f := by
    apply twoCellEquiv.injective
    change eqToHom (homFunctor_obj_map F f) ≫
      (SSet.mapHomotopyCategory (F.map X Y)).map (𝟙 ((homFunctor X Y).obj f)) ≫
        eqToHom (homFunctor_obj_map F f).symm = 𝟙 _
    simp
  map_comp {f g h} α β := by
    apply twoCellEquiv.injective
    let G := SSet.mapHomotopyCategory (F.map X Y)
    change eqToHom (homFunctor_obj_map F f) ≫ G.map (twoCellEquiv α ≫ twoCellEquiv β) ≫
        eqToHom (homFunctor_obj_map F h).symm =
      (eqToHom (homFunctor_obj_map F f) ≫ G.map (twoCellEquiv α) ≫
        eqToHom (homFunctor_obj_map F g).symm) ≫
      eqToHom (homFunctor_obj_map F g) ≫ G.map (twoCellEquiv β) ≫
        eqToHom (homFunctor_obj_map F h).symm
    erw [G.map_comp]
    simp only [Category.assoc]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

/-- Under the native comparison the local action is exactly the functor
induced by the simplicial hom map. -/
theorem mapHom_comp_homFunctor (X Y : C) :
    mapHom F X Y ⋙ homFunctor (F.obj X) (F.obj Y) =
      homFunctor X Y ⋙ SSet.mapHomotopyCategory (F.map X Y) := by
  refine CategoryTheory.Functor.ext (homFunctor_obj_map F) ?_
  intro f g α
  rfl

open CatEnrichedOrdinary in
private theorem base_mapHom {f g : of X ⟶ of Y} (α : f ⟶ g) :
    Hom.base ((mapHom F X Y).map α) = eqToHom (homFunctor_obj_map F f) ≫
      ((changeEnrichment F).map X Y).toFunctor.map (Hom.base α) ≫
        eqToHom (homFunctor_obj_map F g).symm := rfl

open CatEnrichedOrdinary in
private theorem base_hComp {f f' : of X ⟶ of Y} {g g' : of Y ⟶ of Z}
    (α : f ⟶ f') (β : g ⟶ g') :
    HEq (((changeEnrichment F).map X Z).toFunctor.map
      (CatEnriched.hComp (C := TransportEnrichment SSet.hoFunctor.{v} C) (Hom.base α) (Hom.base β)))
      (CatEnriched.hComp (C := TransportEnrichment SSet.hoFunctor.{v} D)
        (((changeEnrichment F).map X Y).toFunctor.map (Hom.base α))
        (((changeEnrichment F).map Y Z).toFunctor.map (Hom.base β))) :=
  congr_arg_heq (·.toFunctor.map (X := (_, _)) (Y := (_, _)) (Hom.base α, Hom.base β))
    ((changeEnrichment F).map_comp X Y Z)

/-- The local actions compose on 1-cells by the ordinary functor law. -/
theorem mapHom_obj_comp (f : of X ⟶ of Y) (g : of Y ⟶ of Z) :
    (mapHom F X Z).obj (f ≫ g) = (mapHom F X Y).obj f ≫ (mapHom F Y Z).obj g :=
  (underlyingFunctor F).map_comp f g

open CatEnrichedOrdinary in
set_option backward.isDefEq.respectTransparency false in
/-- The induced local actions preserve the horizontal composition of
2-cells, with the endpoints identified by the ordinary functor law. -/
theorem mapHom_hComp {f f' : of X ⟶ of Y} {g g' : of Y ⟶ of Z}
    (α : f ⟶ f') (β : g ⟶ g') :
    (mapHom F X Z).map (hComp α β) = eqToHom (mapHom_obj_comp F f g) ≫
      hComp ((mapHom F X Y).map α) ((mapHom F Y Z).map β) ≫
        eqToHom (mapHom_obj_comp F f' g').symm := by
  apply Hom.ext
  simp only [base_mapHom, Hom.base_comp, Hom.base_eqToHom, hComp, base_mk,
    Functor.map_comp, eqToHom_map, ← heq_eq_eq, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [← CatEnriched.hComp_comp, ← CatEnriched.hComp_comp,
    CatEnriched.eqToHom_hComp_eqToHom, CatEnriched.eqToHom_hComp_eqToHom,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact base_hComp F α β

/-- The strict 2-functor on the native homotopy 2-categories. Strictness
of the two bicategories supplies the unitors and associator laws. -/
def mapEnriched : StrictPseudofunctor (HomotopyTwoCategory C) (HomotopyTwoCategory D) :=
  StrictPseudofunctor.mk'' {
    toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun X ↦ of (F.obj X))
      (fun X Y ↦ mapHom F X Y)
    map_id X := (underlyingFunctor F).map_id X
    map_comp f g := mapHom_obj_comp F f g
    map₂_whisker_left := by
      intro X Y Z f g g' α
      have h := mapHom_hComp F (𝟙 f) α
      rw [(mapHom F X Y).map_id] at h
      exact h
    map₂_whisker_right := by
      intro X Y Z f f' α g
      have h := mapHom_hComp F α (𝟙 g)
      rw [(mapHom F Y Z).map_id] at h
      exact h }

/-- The two conditions for a biequivalence of homotopy 2-categories from
Proposition 10.3.1, imposed on the actual strict 2-functor. -/
structure IsBiequivalence
    (G : StrictPseudofunctor (HomotopyTwoCategory C) (HomotopyTwoCategory D)) : Prop where
  /-- Every object of the target is equivalent to an image object. -/
  essSurj : ∀ Y, ∃ X, Nonempty (Bicategory.Equivalence (G.obj X) Y)
  /-- Every functor on hom-categories is an equivalence. -/
  localEquivalence : ∀ X Y, (G.mapFunctor X Y).IsEquivalence

end InfinityCosmos.HomotopyTwoCategory

open InfinityCosmos.HomotopyTwoCategory

namespace CosmologicalFunctor

variable {K : InfinityCosmos C} {L : InfinityCosmos D} (F : CosmologicalFunctor K L)

/-- A cosmological functor induces a strict 2-functor between the native
homotopy 2-categories of the two ∞-cosmoi. -/
def homotopyTwoFunctor :
    StrictPseudofunctor (HomotopyTwoCategory C) (HomotopyTwoCategory D) :=
  mapEnriched F.enriched

/-- The action on objects is the original object action. -/
theorem homotopyTwoFunctor_obj (X : C) :
    F.homotopyTwoFunctor.obj (of X) = of ((underlyingFunctor F.enriched).obj X) := rfl

/-- The action on 1-cells is the underlying ordinary functor. -/
theorem homotopyTwoFunctor_map {X Y : C} (f : X ⟶ Y) :
    F.homotopyTwoFunctor.map (ofHom f) = ofHom ((underlyingFunctor F.enriched).map f) := rfl

/-- On the original 2-cells the induced functor applies the homotopy
category map, changing endpoints by the vertex equation. -/
theorem homotopyTwoFunctor_map₂ {X Y : C} {f g : of X ⟶ of Y} (α : f ⟶ g) :
    twoCellEquiv (X := F.enriched.obj X) (Y := F.enriched.obj Y)
      (F.homotopyTwoFunctor.map₂ α) =
      eqToHom (homFunctor_obj_map F.enriched f) ≫
        (SSet.mapHomotopyCategory (F.enriched.map X Y)).map (twoCellEquiv α) ≫
          eqToHom (homFunctor_obj_map F.enriched g).symm := rfl

/-- The actual local functor identifies with the induced map on the
homotopy categories of the two simplicial homs. -/
theorem homotopyTwoFunctor_mapFunctor_comp_homFunctor (X Y : C) :
    F.homotopyTwoFunctor.mapFunctor (of X) (of Y) ⋙
        homFunctor (F.enriched.obj X) (F.enriched.obj Y) =
      homFunctor X Y ⋙ SSet.mapHomotopyCategory (F.enriched.map X Y) :=
  mapHom_comp_homFunctor F.enriched X Y

variable {F}

/-- A cosmological biequivalence induces a local equivalence on the
native hom-categories. -/
theorem IsBiequivalence.isEquivalence_mapFunctor (hF : F.IsBiequivalence) (X Y : C) :
    (F.homotopyTwoFunctor.mapFunctor (of X) (of Y)).IsEquivalence := by
  let G : (sHom X Y).HomotopyCategory ⥤
      (sHom (F.enriched.obj X) (F.enriched.obj Y)).HomotopyCategory :=
    SSet.mapHomotopyCategory (F.enriched.map X Y)
  let := K.functorSpaceQuasicategory X Y
  let := L.functorSpaceQuasicategory (F.enriched.obj X) (F.enriched.obj Y)
  let : G.IsEquivalence :=
    SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences (hF.localEquivalence X Y)
  have : (mapHom F.enriched X Y ⋙
      homFunctor (F.enriched.obj X) (F.enriched.obj Y)).IsEquivalence := by
    rw [mapHom_comp_homFunctor]
    exact Functor.isEquivalence_trans (homFunctor X Y) G
  exact Functor.isEquivalence_of_comp_right (mapHom F.enriched X Y)
    (homFunctor (F.enriched.obj X) (F.enriched.obj Y))

/-- Riehl–Verity 10.3.1. A cosmological biequivalence induces a
biequivalence of homotopy 2-categories. -/
theorem IsBiequivalence.toHomotopyTwoCategory (hF : F.IsBiequivalence) :
    HomotopyTwoCategory.IsBiequivalence F.homotopyTwoFunctor where
  essSurj Y := essSurj_of_isBiequivalence hF Y
  localEquivalence X Y := hF.isEquivalence_mapFunctor X Y

end CosmologicalFunctor

namespace CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- Zero row induces a biequivalence of homotopy 2-categories. -/
theorem rowZeroHomotopyTwoFunctor_isBiequivalence :
    HomotopyTwoCategory.IsBiequivalence rowZeroCosmologicalFunctor.{u}.homotopyTwoFunctor :=
  rowZeroCosmologicalFunctor_isBiequivalence.toHomotopyTwoCategory

/-- The coherent nerve induces a biequivalence of homotopy 2-categories. -/
theorem coherentNerveHomotopyTwoFunctor_isBiequivalence :
    HomotopyTwoCategory.IsBiequivalence coherentNerveCosmologicalFunctor.{u}.homotopyTwoFunctor :=
  coherentNerveCosmologicalFunctor_isBiequivalence.toHomotopyTwoCategory

-- The walking arrow gives a 2-cell between distinct maps from the point.
-- Under the coherent nerve the image is represented by the image edge
-- with the prescribed endpoints, and it has no inverse.
open MonoidalCategory in
example :
    let A : SSet.QCat.{0} := ⟨𝟙_ SSet, (SSet.quasicategory_iff_of_isTerminal (𝟙 _)
      CartesianMonoidalCategory.isTerminalTensorUnit).2 ⟨SSet.innerFibrations.of_isIso _⟩⟩
    let B : SSet.QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let N := coherentNerveCosmologicalFunctor.{0}
    ∃ f g : of A ⟶ of B, ∃ e : (sHom A B).Edge (homEquiv' A B f) (homEquiv' A B g),
      let α : f ⟶ g := twoCellEquiv.symm (SSet.HomotopyCategory.homMk e)
      f ≠ g ∧ ¬ IsIso α ∧ ¬ IsIso (N.homotopyTwoFunctor.map₂ α) ∧
        twoCellEquiv (X := N.enriched.obj A) (Y := N.enriched.obj B)
          (N.homotopyTwoFunctor.map₂ α) =
        eqToHom (homFunctor_obj_map N.enriched f) ≫
          SSet.HomotopyCategory.homMk (e.map (N.enriched.map A B)) ≫
            eqToHom (homFunctor_obj_map N.enriched g).symm := by
  intro A B N
  let i : nerve (Fin 2) ≅ sHom A B :=
    (MonoidalClosed.unitNatIso (C := SSet)).app (nerve (Fin 2))
  let x : nerve (Fin 2) _⦋0⦌ := nerveEquiv.symm 0
  let y : nerve (Fin 2) _⦋0⦌ := nerveEquiv.symm 1
  let f := ofHom ((homEquiv' A B).symm (i.hom.app _ x))
  let g := ofHom ((homEquiv' A B).symm (i.hom.app _ y))
  have hx : homEquiv' A B f = i.hom.app _ x := (homEquiv' A B).apply_symm_apply _
  have hy : homEquiv' A B g = i.hom.app _ y := (homEquiv' A B).apply_symm_apply _
  let d : (nerve (Fin 2)).Edge x y := nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  let e := (d.map i.hom).ofEq hx.symm hy.symm
  let α : f ⟶ g := twoCellEquiv.symm (SSet.HomotopyCategory.homMk e)
  have noBack (β : g ⟶ f) : False := by
    let := quasicategoryInfinityCosmos.functorSpaceQuasicategory A B
    obtain ⟨b, _⟩ := exists_edge β
    have hi (z : nerve (Fin 2) _⦋0⦌) : i.inv.app _ (i.hom.app _ z) = z := by
      rw [← NatTrans.comp_app_apply, i.hom_inv_id]
      rfl
    let r := ((b.ofEq hy hx).map i.inv).ofEq (hi y) (hi x)
    exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv r))
  refine ⟨f, g, e, fun h ↦ noBack (eqToHom h.symm), fun h ↦ noBack (inv α), ?_, rfl⟩
  intro h
  let G := N.homotopyTwoFunctor.mapFunctor (of A) (of B)
  let : G.IsEquivalence := coherentNerveHomotopyTwoFunctor_isBiequivalence.localEquivalence _ _
  let : IsIso (G.map α) := h
  let := isIso_of_reflects_iso α G
  exact noBack (inv α)

end CompleteSegalSpaces

end

end LeanFormalizations
