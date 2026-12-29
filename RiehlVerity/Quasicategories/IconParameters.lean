module

public import LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
public import LeanFormalizations.Quasicategories.DiscreteTargetLabels
import all LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
import LeanFormalizations.Quasicategories.EnrichedColimitObjects
import LeanFormalizations.Quasicategories.StrictRelativeExtensionFamilies

/-!
# Parameters of the simplicial set of icons

[Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Observation 4.4.1, pp.847–848](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=46),
also used in Observation 4.4.14. The homwise power keeps the objects of the
target. Hence an enriched functor into it has a **single** object function.
A map to the global icon simplicial set can vary that function across
components. Separate this issue from representation at a fixed label.

Mathlib [standard simplices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L322-L325)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright 2021
Kim Morrison), [components](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/PiZero.lean#L30-L108)
by Joël Riou (copyright 2026). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.IconParameters

open RightMappingComparison FixedFunctionMappingSpace DiscreteTargetLabels

variable {C D : SCat.{u}} {X Y : SSet.{u}}

abbrev Maps (C D : SCat.{u}) (X : SSet.{u}) :=
  EnrichedFunctor SSet.{u} C (power X D)

def restrict (i : X ⟶ Y) (F : Maps C D Y) : Maps C D X :=
  F.comp SSet (restrictPower i D)

theorem restrict_id (F : Maps C D X) : restrict (𝟙 X) F = F := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  refine (Category.comp_id _).trans ?_
  let H := (show D from F.obj x) ⟶[SSet] (show D from F.obj y)
  change F.map x y ≫ (MonoidalClosed.pre (𝟙 X)).app H = F.map x y
  rw [MonoidalClosed.pre_id, NatTrans.id_app]
  exact Category.comp_id _

theorem restrict_comp {Z : SSet.{u}} (i : X ⟶ Y) (j : Y ⟶ Z) (F : Maps C D Z) :
    restrict (i ≫ j) F = restrict i (restrict j F) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  refine (Category.comp_id _).trans ?_
  let H := (show D from F.obj x) ⟶[SSet] (show D from F.obj y)
  change F.map x y ≫ (MonoidalClosed.pre (i ≫ j)).app H =
    (F.map x y ≫ (MonoidalClosed.pre j).app H) ≫ (MonoidalClosed.pre i).app H
  rw [MonoidalClosed.pre_map, NatTrans.comp_app]
  exact (Category.assoc _ _ _).symm

/-- The original degreewise definition, with no object function specified. -/
def icon (C D : SCat.{u}) : SSet.{u} where
  obj d := Maps C D (stdSimplex.obj d.unop)
  map i := TypeCat.ofHom (restrict (stdSimplex.map i.unop))
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro F
    change restrict (stdSimplex.map (𝟙 d.unop)) F = _
    exact (congrArg (fun j ↦ restrict j F) (stdSimplex.map_id d.unop)).trans (restrict_id F)
  map_comp {d e g} i j := by
    apply ConcreteCategory.hom_ext
    intro F
    change restrict (stdSimplex.map (j.unop ≫ i.unop)) F = _
    rw [stdSimplex.map_comp, restrict_comp]
    rfl

/-- Restrict a single powered functor to every parameter simplex. -/
def compare (F : Maps C D X) : X ⟶ icon C D where
  app d := TypeCat.ofHom fun x ↦ restrict (yonedaEquiv.symm x) F
  naturality d e i := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (congrArg (fun j ↦ restrict j F)
      (yonedaEquiv_symm_naturality_left i.unop x).symm).trans (restrict_comp _ _ F)

def labels (C D : SCat.{u}) : icon C D ⟶ disc (C → D) where
  app _ := TypeCat.ofHom fun F ↦ F.obj
  naturality _ _ _ := rfl

theorem compare_labels (F : Maps C D X) :
    compare F ≫ labels C D = SSet.const (show C → D from F.obj) := rfl

variable (φ : C → D)

def atDegree (d : SimplexCategoryᵒᵖ) :
    (space φ).obj d ≃ Fixed φ (stdSimplex.obj d.unop) :=
  yonedaEquiv.symm.trans (represent φ _)

theorem degree_map {d e : SimplexCategoryᵒᵖ} (i : d ⟶ e) (x : (space φ).obj d) :
    (atDegree φ e ((space φ).map i x)).val =
      (icon C D).map i (atDegree φ d x).val := by
  change (represent φ _ (yonedaEquiv.symm ((space φ).map i x))).val = _
  exact (congrArg (fun f ↦ (represent φ _ f).val)
    (yonedaEquiv_symm_naturality_left i.unop x).symm).trans
    (represent_natural φ (stdSimplex.map i.unop) (yonedaEquiv.symm x))

/-- Inclusion of the mounted fixed-object-function space. -/
def includeLabel : space φ ⟶ icon C D where
  app d := TypeCat.ofHom fun x ↦ (atDegree φ d x).val
  naturality _ _ i := ConcreteCategory.hom_ext _ _ (degree_map φ i)

theorem compare_represent (f : X ⟶ space φ) :
    compare (C := C) (D := D) (represent φ X f).val = f ≫ includeLabel φ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  have h : yonedaEquiv.symm x ≫ f = yonedaEquiv.symm (f.app d x) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have e := represent_natural φ (yonedaEquiv.symm x) f
  rw [h] at e
  exact e.symm

/-- Exact fixed-label factorization, including empty parameter spaces. -/
theorem fixed_iff (f : X ⟶ icon C D) :
    f ≫ labels C D = SSet.const φ ↔ ∃! g : X ⟶ space φ, g ≫ includeLabel φ = f := by
  constructor
  · intro h
    have lift (d) (x : X.obj d) : ∃ y, (includeLabel φ).app d y = f.app d x := by
      have e := ConcreteCategory.congr_hom (congr_app h d) x
      obtain ⟨y, hy⟩ := (atDegree φ d).surjective ⟨f.app d x, e⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    have inj (d) : Function.Injective ((includeLabel φ).app d) :=
      fun _ _ h ↦ (atDegree φ d).injective (Subtype.ext h)
    choose g hg using lift
    refine ⟨{ app := fun d ↦ TypeCat.ofHom (g d), naturality := ?_ }, ?_, ?_⟩
    · intro d e i
      apply ConcreteCategory.hom_ext
      intro x
      apply inj e
      exact (hg _ _).trans (((NatTrans.naturality_apply f i x).trans
        (congrArg ((icon C D).map i) (hg d x).symm)).trans
          (NatTrans.naturality_apply (includeLabel φ) i (g d x)).symm)
    · apply NatTrans.ext
      funext d
      exact ConcreteCategory.hom_ext _ _ (hg d)
    · intro t ht
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro x
      exact inj d ((ConcreteCategory.congr_hom (congr_app ht d) x).trans (hg d x).symm)
  · rintro ⟨g, rfl, _⟩
    apply NatTrans.ext
    funext d
    exact ConcreteCategory.hom_ext _ _ fun x ↦ (atDegree φ d (g.app d x)).property

theorem unique_lift {f : X ⟶ icon C D} (h : f ≫ labels C D = SSet.const φ) :
    ∃! F : Fixed φ X, compare (C := C) (D := D) F.val = f := by
  obtain ⟨g, hg, hu⟩ := (fixed_iff φ f).mp h
  refine ⟨represent φ X g, (compare_represent φ g).trans hg, fun F hF ↦ ?_⟩
  obtain ⟨k, rfl⟩ := (represent φ X).surjective F
  rw [compare_represent] at hF
  exact congrArg (represent φ X) (hu k hF)

variable {φ}

theorem ext {F G : Maps C D X} (ho : F.obj = G.obj) (h : compare F = compare G) : F = G := by
  have e := unique_lift (C := C) (D := D) F.obj (compare_labels F)
  exact congrArg Subtype.val (e.unique (y₁ := ⟨F, rfl⟩) (y₂ := ⟨G, ho.symm⟩) rfl h.symm)

/-- The label is part of the data. Even if there are no simplices to
test, the powered functor still specifies its action on objects. -/
abbrev Labelled (C D : SCat.{u}) (X : SSet.{u}) :=
  Σ φ : C → D, { f : X ⟶ icon C D // f ≫ labels C D = SSet.const φ }

def record (F : Maps C D X) : Labelled C D X :=
  ⟨F.obj, compare F, compare_labels F⟩

theorem record_bijective : Function.Bijective (record (C := C) (D := D) (X := X)) := by
  constructor
  · intro F G h
    exact ext (congrArg Sigma.fst h) (congrArg (fun z ↦ z.2.val) h)
  · rintro ⟨φ, f, h⟩
    obtain ⟨⟨F, hF⟩, he, _⟩ := unique_lift φ h
    subst φ
    subst f
    exact ⟨F, rfl⟩

noncomputable def classification (C D : SCat.{u}) (X : SSet.{u}) :
    Maps C D X ≃ Labelled C D X :=
  Equiv.ofBijective record record_bijective

theorem classification_obj (F : Maps C D X) :
    (classification C D X F).1 = F.obj := rfl

theorem classification_map (F : Maps C D X) :
    (classification C D X F).2.val = compare F := rfl

theorem compare_natural (i : X ⟶ Y) (F : Maps C D Y) :
    compare (restrict i F) = i ≫ compare F := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  have e : yonedaEquiv.symm x ≫ i = yonedaEquiv.symm (i.app d x) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (restrict_comp (yonedaEquiv.symm x) i F).symm.trans (congrArg (fun k ↦ restrict k F) e)

theorem bijective [X.IsConnected] :
    Function.Bijective (compare (C := C) (D := D) (X := X)) := by
  obtain ⟨x⟩ := (inferInstance : X.Nonempty)
  constructor
  · intro F G h
    exact ext (congrArg (fun f ↦ (f ≫ labels C D).app (op ⦋0⦌) x) h) h
  · intro f
    obtain ⟨k, hk⟩ := (labelEquiv X (C → D)).surjective (f ≫ labels C D)
    have e : f ≫ labels C D = SSet.const (k (π₀.mk x)) := by
      rw [← hk]
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro z
      exact congrArg k (Subsingleton.elim (simplexClass z) (π₀.mk x))
    obtain ⟨F, hF, _⟩ := unique_lift _ e
    exact ⟨F.val, hF⟩

open SimplicialCategoryGenerators EnrichedColimitObjects

noncomputable section

private def choosePoint {T : Type u} (t : T) (X : SSet.{u}) :
    Fixed (C := pointShape) (D := unitHoms T) (fun _ ↦ t) X :=
  represent _ X (constantMap X (toCodiscrete (C := pointShape) (fun _ ↦ t)) rfl)

private def varying {T : Type u} (a : X ⟶ disc T) : X ⟶ icon pointShape (unitHoms T) where
  app d := TypeCat.ofHom fun x ↦
    (SSet.const (X := X) (Y := icon pointShape (unitHoms T))
      (choosePoint (a.app d x) Δ[0]).val).app d x
  naturality d e i := by
    apply ConcreteCategory.hom_ext
    intro x
    have h : a.app e (X.map i x) = a.app d x := a.naturality_apply i x
    let g (t : T) : X ⟶ icon pointShape (unitHoms T) := SSet.const (choosePoint t Δ[0]).val
    exact (congrArg (fun t ↦ (g t).app e (X.map i x)) h).trans
      (NatTrans.naturality_apply (g (a.app d x)) i x)

private theorem varying_label {T : Type u} (a : X ⟶ disc T) (d) (x : X.obj d) :
    ((varying a).app d x).obj PUnit.unit = a.app d x :=
  congrFun (choosePoint (a.app d x) Δ[0]).property PUnit.unit

/-- Even surjectivity uniformly in the two categories forces connectedness.
Use the parameter's own components as objects of the test target. -/
theorem connected_of_surjective
    (h : ∀ C D : SCat.{u}, Function.Surjective (compare (C := C) (D := D) (X := X))) :
    X.IsConnected := by
  obtain ⟨F, e⟩ := h _ _ (varying (projection X))
  let c : π₀ X := F.obj PUnit.unit
  apply (SSet.isConnected_iff_nonempty_unique X).mpr
  refine ⟨⟨⟨c⟩, fun z ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := π₀.mk_surjective z
  have eq := varying_label (projection X) _ x
  rw [← e] at eq
  exact (simplexClass_vertex x).symm.trans eq.symm

theorem bijective_iff_connected (X : SSet.{u}) :
    (∀ C D : SCat.{u}, Function.Bijective (compare (C := C) (D := D) (X := X))) ↔
      X.IsConnected :=
  ⟨fun h ↦ connected_of_surjective fun C D ↦ (h C D).2, fun _ _ _ ↦ bijective⟩

end

end LeanFormalizations.Quasicategories.IconParameters
