module

public import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoCategory
public import LeanFormalizations.InfinityCosmos.SliceFunctorSpaces
public import LeanFormalizations.InfinityCosmos.StrictSliceAdjunction

/-!
# The comparison between the two slices

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 3.6.1 and
Proposition 3.6.2. The enriched slice and the strict slice of the
homotopy 2-category have the same objects and 1-cells. On 2-cells the
comparison is induced by the inclusion of each simplicial fiber. The
two projections of the pullback give fullness and conservativity by
Lemma 3.1.5. This uses just the enrichment of the slice.

We use Mathlib's
[prelax functor from local functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Prelax.lean#L123-L130)
by Yuma Mizuno and Calle Sönne (copyright (c) 2024 Calle Sönne), the
[strict pseudofunctor constructor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/StrictPseudofunctor.lean#L151-L170)
by Calle Sönne (copyright (c) 2025 Calle Sönne), and the
[subsingleton instances for homotopy categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L456-L471)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario
Carneiro and Emily Riehl). All rights reserved. Mathlib is licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory SimplicialCategory
open CartesianMonoidalCategory (toUnit isTerminalTensorUnit)
open scoped Simplicial Bicategory

universe u v

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

noncomputable section

/-- A smothering 2-functor is surjective on objects and locally smothering. -/
structure IsSmotheringTwoFunctor {D E : Type*} [Bicategory D] [Bicategory E]
    [Bicategory.Strict D] [Bicategory.Strict E] (G : StrictPseudofunctor D E) : Prop where
  /-- Every object has a strict preimage. -/
  surjective : Function.Surjective G.obj
  /-- Every local functor is surjective on objects, full and conservative. -/
  locally : ∀ X Y, IsSmothering (G.mapFunctor X Y)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C} {B : C}

namespace Slice

/-- The same projection viewed in the strict slice of the homotopy 2-category. -/
abbrev asObj (p : K.Slice B) : IsofibrationSlice K B := p

/-- The same strict triangle viewed as a 1-cell of that slice. -/
abbrev asMap {p q : K.Slice B} (f : of p ⟶ of q) : asObj p ⟶ asObj q := f

/-- The underlying enriched functor takes a triangle to its map of domains. -/
theorem endpoint {p q : K.Slice B} (f : of p ⟶ of q) :
    ofHom (show p ⟶ q from f).left = (mapHom (forget K B) p q).obj f := by
  have h := point_forget_symm p q (eHomEquiv SSet (show p ⟶ q from f))
  erw [Equiv.symm_apply_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The action of the fiber inclusion with endpoints the actual maps of domains. -/
def ambient (p q : K.Slice B) : (of p ⟶ of q) ⥤ (of p.left ⟶ of q.left) where
  obj f := ofHom (show p ⟶ q from f).left
  map {f g} α := eqToHom (endpoint f) ≫ (mapHom (forget K B) p q).map α ≫ eqToHom (endpoint g).symm
  map_id f := by simp
  map_comp α β := by simp

theorem ambient_eq (p q : K.Slice B) :
    ambient p q = mapHom (forget K B) p q :=
  CategoryTheory.Functor.ext endpoint (fun _ _ _ ↦ rfl)

theorem ambient_comp (p q : K.Slice B) :
    ambient p q ⋙ homFunctor p.left q.left =
      homFunctor p q ⋙ SSet.mapHomotopyCategory ((forget K B).map p q) := by
  rw [ambient_eq]
  exact mapHom_comp_homFunctor (forget K B) p q

open CatEnrichedOrdinary in
private theorem transport_hComp
    (L : ∀ p q : K.Slice B, (of p ⟶ of q) ⥤ (of p.left ⟶ of q.left))
    (hL : L = fun p q ↦ mapHom (forget K B) p q)
    {p q r : K.Slice B} {f f' : of p ⟶ of q} {g g' : of q ⟶ of r}
    (α : f ⟶ f') (β : g ⟶ g')
    (e : (L p r).obj (f ≫ g) = (L p q).obj f ≫ (L q r).obj g)
    (e' : (L p r).obj (f' ≫ g') = (L p q).obj f' ≫ (L q r).obj g') :
    (L p r).map (hComp α β) = eqToHom e ≫
      hComp ((L p q).map α) ((L q r).map β) ≫ eqToHom e'.symm := by
  subst L
  exact mapHom_hComp (forget K B) α β

private theorem unit_quasicategory : SSet.Quasicategory (𝟙_ SSet.{v}) :=
  (SSet.quasicategory_iff_of_isTerminal (𝟙 _) isTerminalTensorUnit).2
    ⟨SSet.innerFibrations.of_isIso _⟩

private def IsCast {D : Type*} [Category D] {x y : D} (a : x ⟶ y) : Prop :=
  ∃ h : x = y, a = eqToHom h

open SimplexCategory.Truncated in
private theorem unit_cast {x y : (𝟙_ SSet.{v}).HomotopyCategory} (a : x ⟶ y) :
    IsCast a := by
  let : Unique (((SSet.truncation 2).obj (𝟙_ SSet.{v})).obj (.op ⦋0⦌₂)) :=
    inferInstanceAs (Unique PUnit.{v+1})
  let : Subsingleton (((SSet.truncation 2).obj (𝟙_ SSet.{v})).obj (.op ⦋1⦌₂)) :=
    inferInstanceAs (Subsingleton PUnit.{v+1})
  exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

private theorem unit_iso {x y : (𝟙_ SSet.{v}).HomotopyCategory} (a : x ⟶ y) : IsIso a := by
  rw [(unit_cast a).choose_spec]
  infer_instance

private theorem map_cast {D E : Type*} [Category D] [Category E] (F : D ⥤ E)
    {x y : D} {a : x ⟶ y} (ha : IsCast a) : IsCast (F.map a) := by
  obtain ⟨h, rfl⟩ := ha
  exact ⟨_, eqToHom_map F h⟩

private theorem fiber_eq (p q : K.Slice B) :
    SSet.mapHomotopyCategory ((forget K B).map p q) ⋙
      SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} p.left).map q.projection) =
    SSet.mapHomotopyCategory (toUnit (sHom p q)) ⋙
      SSet.mapHomotopyCategory (eHomEquiv SSet p.projection) := by
  have h := congrArg SSet.hoFunctor.map (isPullback p q).w
  erw [Functor.map_comp, Functor.map_comp _ (toUnit (sHom p q))] at h
  exact congrArg Cat.Hom.toFunctor h

/-- Postcomposition takes every image 2-cell to an identity over the base. -/
theorem ambient_over {p q : K.Slice B} {f g : of p ⟶ of q} (α : f ⟶ g) :
    (ambient p q).map α ▷ ofHom q.projection =
      eqToHom (show (ambient p q).obj f ≫ ofHom q.projection =
        (ambient p q).obj g ≫ ofHom q.projection from
          (triangle (show p ⟶ q from f)).trans (triangle (show p ⟶ q from g)).symm) := by
  let : SSet.Quasicategory (sHom p.left q.left) := K.functorSpaceQuasicategory _ _
  have h : IsCast ((ambient p q ⋙ Bicategory.postcomp (of p.left) (ofHom q.projection) ⋙
      homFunctor p.left B).map α) := by
    rw [postcomp_comp_homFunctor]
    unfold postcomposition
    erw [← Functor.assoc, ambient_comp, Functor.assoc, fiber_eq]
    exact map_cast (SSet.mapHomotopyCategory (eHomEquiv SSet p.projection)) (unit_cast _)
  apply (homFunctor p.left B).map_injective
  rw [eqToHom_map]
  exact h.choose_spec

/-- The induced functor on each hom category, landing in cells over the base. -/
def comparisonHom (p q : K.Slice B) : (of p ⟶ of q) ⥤ (asObj p ⟶ asObj q) where
  obj := asMap
  map α := ⟨(ambient p q).map α, ambient_over α⟩
  map_id f := StrictSlice.cell_ext ((ambient p q).map_id f)
  map_comp α β := StrictSlice.cell_ext ((ambient p q).map_comp α β)

/-- The comparison from the homotopy 2-category of the enriched slice to
the strict slice of the homotopy 2-category. -/
def comparisonTwoFunctor (K : InfinityCosmos C) (B : C) :
    StrictPseudofunctor (HomotopyTwoCategory (K.Slice B)) (IsofibrationSlice K B) :=
  StrictPseudofunctor.mk'' {
    toPrelaxFunctor := PrelaxFunctor.mkOfHomFunctors (fun p ↦ asObj p)
      (fun p q ↦ comparisonHom p q)
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by
      intro p q r f g g' α
      have h := transport_hComp ambient (funext fun a ↦ funext fun b ↦ ambient_eq a b)
        (𝟙 f) α rfl rfl
      rw [(ambient p q).map_id] at h
      exact StrictSlice.cell_ext h
    map₂_whisker_right := by
      intro p q r f f' α g
      have h := transport_hComp ambient (funext fun a ↦ funext fun b ↦ ambient_eq a b)
        α (𝟙 g) rfl rfl
      rw [(ambient q r).map_id] at h
      exact StrictSlice.cell_ext h }

theorem comparisonTwoFunctor_obj (p : K.Slice B) :
    (comparisonTwoFunctor K B).obj (of p) = asObj p := rfl

theorem comparisonTwoFunctor_map {p q : K.Slice B} (f : of p ⟶ of q) :
    (comparisonTwoFunctor K B).map f = asMap f := rfl

/-- After forgetting the condition over the base, the local functor is the
homotopy category map of the actual fiber inclusion. -/
theorem comparisonTwoFunctor_local (p q : K.Slice B) :
    (comparisonTwoFunctor K B).mapFunctor (of p) (of q) ⋙
      (forgetSlice K B).mapFunctor (asObj p) (asObj q) ⋙ homFunctor p.left q.left =
    homFunctor p q ⋙ SSet.mapHomotopyCategory ((forget K B).map p q) :=
  ambient_comp p q

/-- The explicit formula on 2-cells with endpoints identified. -/
theorem comparisonTwoFunctor_map₂ {p q : K.Slice B} {f g : of p ⟶ of q} (α : f ⟶ g) :
    (homFunctor p.left q.left).map ((forgetSlice K B).map₂ ((comparisonTwoFunctor K B).map₂ α)) =
      eqToHom (Functor.congr_obj (comparisonTwoFunctor_local p q) f) ≫
        (SSet.mapHomotopyCategory ((forget K B).map p q)).map ((homFunctor p q).map α) ≫
        eqToHom (Functor.congr_obj (comparisonTwoFunctor_local p q) g).symm :=
  Functor.congr_hom (comparisonTwoFunctor_local p q) α

-- Quantifying over the arrows after specifying both functors makes the
-- lifting property invariant under the endpoint changes in ambient_comp.
private def FullOver {D E T : Type*} [Category D] [Category E] [Category T]
    (L : D ⥤ E) (G : E ⥤ T) : Prop :=
  ∀ {x y : D} (a : L.obj x ⟶ L.obj y), IsCast (G.map a) → ∃ t : x ⟶ y, L.map t = a

private theorem ambient_fullOver (p q : K.Slice B) :
    FullOver (ambient p q ⋙ homFunctor p.left q.left)
      (SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} p.left).map q.projection)) := by
  rw [ambient_comp]
  intro f g a ha
  let : SSet.Quasicategory (𝟙_ SSet.{v}) := unit_quasicategory
  let : SSet.Quasicategory ((eCoyoneda SSet.{v} p.left).obj B) :=
    K.functorSpaceQuasicategory p.left B
  let : SSet.Quasicategory (sHom ((forget K B).obj p) ((forget K B).obj q)) :=
    K.functorSpaceQuasicategory p.left q.left
  let : SSet.InnerFibration (show sHom ((forget K B).obj p) ((forget K B).obj q) ⟶
      (eCoyoneda SSet.{v} p.left).obj B from (eCoyoneda SSet.{v} p.left).map q.projection) :=
    ((SSet.quasicategoryIsofibrations_iff _).mp (K.representable_isofibration p.left q.prop)).1
  have e : (SSet.mapHomotopyCategory (toUnit (sHom p q))).obj ((homFunctor p q).obj f) =
      (SSet.mapHomotopyCategory (toUnit (sHom p q))).obj ((homFunctor p q).obj g) :=
    SSet.HomotopyCategory.objEquiv.injective (show (_ : PUnit) = _ from Subsingleton.elim _ _)
  obtain ⟨t, _, ht⟩ := exists_hom_of_isPullback_of_innerFibration (isPullback p q).flip
    (x := homEquiv' p q f) (y := homEquiv' p q g) (eqToHom e) a (by
      erw [ha.choose_spec, eqToHom_map, eqToHom_trans, eqToHom_trans]
      rfl)
  exact ⟨twoCellEquiv.symm t, ht⟩

/-- Lift a 2-cell by pairing it with the unique arrow in the homotopy category
of the simplicial unit. The over condition gives compatibility. -/
theorem comparisonHom_full (p q : K.Slice B) : (comparisonHom p q).Full where
  map_surjective := by
    intro f g β
    let : SSet.Quasicategory (sHom p.left q.left) := K.functorSpaceQuasicategory _ _
    have h : IsCast ((postcomposition p.left q.projection).map β.hom) := by
      rw [← postcomp_comp_homFunctor]
      exact map_cast (homFunctor p.left B) ⟨_, β.over⟩
    obtain ⟨α, hα⟩ := ambient_fullOver p q ((homFunctor p.left q.left).map β.hom) h
    exact ⟨α, StrictSlice.cell_ext ((homFunctor p.left q.left).map_injective hα)⟩

/-- The two projections detect isomorphisms, and the projection into the
homotopy category of the simplicial unit is always invertible. -/
theorem comparisonHom_reflectsIsomorphisms (p q : K.Slice B) :
    (comparisonHom p q).ReflectsIsomorphisms where
  reflects := by
    intro f g α h
    let : SSet.Quasicategory (𝟙_ SSet.{v}) := unit_quasicategory
    let : SSet.Quasicategory ((eCoyoneda SSet.{v} p.left).obj B) :=
      K.functorSpaceQuasicategory p.left B
    have hi : IsIso ((ambient p q ⋙ homFunctor p.left q.left).map α) :=
      ((forgetSlice K B).mapFunctor (asObj p) (asObj q) ⋙ homFunctor p.left q.left).map_isIso
        ((comparisonHom p q).map α)
    rw [ambient_comp] at hi
    have : IsIso ((homFunctor p q).map α) := by
      apply (isIso_iff_of_isPullback_of_quasicategoryIsofibrations (isPullback p q).flip
        (K.representable_isofibration p.left q.prop) _).mpr
      refine ⟨?_, hi⟩
      exact unit_iso _
    exact isIso_of_reflects_iso α (homFunctor p q)

/-- Proposition 3.6.2. The comparison is bijective on objects and
on each set of 1-cells, full and conservative on 2-cells. -/
theorem comparisonTwoFunctor_isSmothering (K : InfinityCosmos C) (B : C) :
    Function.Bijective (comparisonTwoFunctor K B).obj ∧
    (∀ p q : HomotopyTwoCategory (K.Slice B),
      Function.Bijective ((comparisonTwoFunctor K B).mapFunctor p q).obj) ∧
    IsSmotheringTwoFunctor (comparisonTwoFunctor K B) :=
  ⟨Function.bijective_id, fun _ _ ↦ Function.bijective_id,
    Function.surjective_id, fun p q ↦
      ⟨Function.surjective_id, comparisonHom_full p q, comparisonHom_reflectsIsomorphisms p q⟩⟩

end Slice

end

end LeanFormalizations.InfinityCosmos
