module

public import LeanFormalizations.Quasicategories.StrictRelativeExtensionFamilies
public import LeanFormalizations.Quasicategories.EnrichedColimitObjects

/-!
# Fixed-object functor families over enriched colimits

Fix the object function on a simplicial category presented by a supplied colimit.
Each leg prescribes an object function on its source, and reversing the diagram
of enriched functors gives a diagram of simplicial mapping spaces. The mapping
space of the colimit is the limit of this actual diagram. The proof glues
functors into the powered target and verifies their prescribed object function
using the jointly surjective object functions of the colimit legs.

This applies in particular to the pushout and limit stages of the corrected
strict relative lift-space argument for HTT A.3.2.24, printed pp. 867–868.
-/

public section

open CategoryTheory Limits EnrichedCategory Opposite
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison EnrichedColimitObjects
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {A B C D : SCat.{u}}

/-- Restrict families to the actual source functor and identify their object
function with the prescribed equal function on its source. -/
@[expose] def restriction (f : A ⟶ B) (φ : B → C) (ψ : A → C) (h : φ ∘ f.obj = ψ) :
    space φ ⟶ space ψ := pre φ f ≫ eqToHom (congrArg (space (C := A) (D := C)) h)

/-- When the labels are literally the composite, restriction is the original `pre` map. -/
theorem restriction_rfl (f : A ⟶ B) (φ : B → C) :
    restriction f φ (φ ∘ f.obj) rfl = pre φ f := by
  simp only [restriction, eqToHom_refl, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- A restricted family is the original powered-target functor precomposed by the
original source functor, even if the specified labels require transport. -/
theorem represent_restriction (f : A ⟶ B) {φ : B → C} {ψ : A → C} (h : φ ∘ f.obj = ψ)
    {K : SSet.{u}} (m : K ⟶ space φ) :
    (represent ψ K (m ≫ restriction f φ ψ h)).val = f ≫ (represent φ K m).val := by
  subst ψ
  change _ = f.comp SSet (represent φ K m).val
  simpa only [restriction, eqToHom_refl, Category.comp_id] using represent_pre f m

/-- Two maps to a fixed-function space are equal if their represented functors
are equal. -/
theorem represent_hom_ext {φ : A → C} {K : SSet.{u}} {m n : K ⟶ space φ}
    (h : (represent φ K m).val = (represent φ K n).val) : m = n :=
  (represent φ K).injective (Subtype.ext h)

set_option backward.isDefEq.respectTransparency false in
/-- Restriction by the original identity functor is the identity of the space. -/
theorem restriction_id (φ : A → C) : restriction (𝟙 A) φ φ rfl = 𝟙 (space φ) := by
  apply represent_hom_ext
  have h := represent_restriction (𝟙 A) (φ := φ) (ψ := φ) rfl (𝟙 (space φ))
  simpa only [Category.id_comp] using h

set_option backward.isDefEq.respectTransparency false in
/-- Restriction is contravariantly functorial, using the actual composite. -/
theorem restriction_comp (f : A ⟶ B) (g : B ⟶ D) {φ : D → C} {ψ : B → C} {χ : A → C}
    (hg : φ ∘ g.obj = ψ) (hf : ψ ∘ f.obj = χ) :
    restriction g φ ψ hg ≫ restriction f ψ χ hf =
      restriction (f ≫ g) φ χ ((congrArg (· ∘ f.obj) hg).trans hf) := by
  apply represent_hom_ext
  rw [represent_restriction f hf]
  have h₁ := represent_restriction g hg (𝟙 (space φ))
  have h₂ := represent_restriction (f ≫ g) ((congrArg (· ∘ f.obj) hg).trans hf) (𝟙 (space φ))
  rw [Category.id_comp] at h₁ h₂
  rw [h₁, h₂, Category.assoc]

/-- Equal source functors induce the same restriction with the prescribed labels. -/
theorem restriction_congr {f g : A ⟶ B} (e : f = g) {φ : B → C} {ψ : A → C}
    (hf : φ ∘ f.obj = ψ) (hg : φ ∘ g.obj = ψ) :
    restriction f φ ψ hf = restriction g φ ψ hg := by
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Source restriction and target postcomposition commute, with the original
object labels transported by the target functor. -/
theorem restriction_post (f : A ⟶ B) (p : C ⟶ D) {φ : B → C} {ψ : A → C}
    (h : φ ∘ f.obj = ψ) :
    restriction f φ ψ h ≫ post ψ p = post φ p ≫
      restriction f (p.obj ∘ φ) (p.obj ∘ ψ) (congrArg (p.obj ∘ ·) h) := by
  apply represent_hom_ext
  rw [represent_post, represent_restriction f (congrArg (p.obj ∘ ·) h)]
  have h₁ := represent_restriction f h (𝟙 (space φ))
  have h₂ := represent_post p (𝟙 (space φ))
  rw [Category.id_comp] at h₁ h₂
  rw [h₁, h₂]
  change (f ≫ (represent φ (space φ) (𝟙 _)).val) ≫ powerMap (space φ) p =
    f ≫ ((represent φ (space φ) (𝟙 _)).val ≫ powerMap (space φ) p)
  exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a constant family gives the constant family of the original
composite, with the prescribed object labels. -/
theorem constantMap_restriction {φ : B → C} {ψ : A → C} (K : SSet.{u}) (a : B ⟶ C)
    (ha : a.obj = φ) (f : A ⟶ B) (h : φ ∘ f.obj = ψ) :
    constantMap K a ha ≫ restriction f φ ψ h =
      constantMap K (f ≫ a) ((congrArg (· ∘ f.obj) ha).trans h) := by
  subst ψ
  rw [restriction_rfl]
  exact constantMap_pre K a ha f

section Colimit

variable {J : Type w} [Category.{v} J] {F : J ⥤ SCat.{u}} (c : Cocone F) (φ : c.pt → C)

/-- Each source in the diagram receives its labels from the actual colimit leg. -/
abbrev colimitLabels (j : J) : F.obj j → C := φ ∘ (c.ι.app j).obj

/-- The prescribed labels commute with every actual diagram map. -/
theorem colimitLabels_comp {j k : J} (f : j ⟶ k) :
    colimitLabels c φ k ∘ (F.map f).obj = colimitLabels c φ j :=
  congrArg (fun q : F.obj j ⟶ c.pt ↦ φ ∘ q.obj) (c.w f)

set_option backward.isDefEq.respectTransparency false in
/-- The contravariant family of fixed-object spaces, with the original colimit
object labels and restriction along every original diagram map. -/
@[expose] def colimitMappingDiagram : Jᵒᵖ ⥤ SSet.{u} where
  obj j := space (colimitLabels c φ j.unop)
  map f := restriction (F.map f.unop) (colimitLabels c φ _) (colimitLabels c φ _) (colimitLabels_comp c φ f.unop)
  map_id j := by
    change restriction (F.map (𝟙 j.unop)) _ _ _ = 𝟙 _
    exact (restriction_congr (F.map_id j.unop) _ rfl).trans (restriction_id _)
  map_comp f g := by
    change restriction (F.map (g.unop ≫ f.unop)) _ _ _ =
      restriction (F.map f.unop) _ _ _ ≫ restriction (F.map g.unop) _ _ _
    rw [restriction_comp]
    exact restriction_congr (F.map_comp g.unop f.unop) _ _

set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction cone from the fixed-object space of the colimit. -/
@[expose] def colimitMappingCone : Cone (colimitMappingDiagram c φ) where
  pt := space φ
  π :=
    { app := fun j ↦ restriction (c.ι.app j.unop) φ (colimitLabels c φ j.unop) rfl
      naturality := fun {j k} f ↦ by
        change 𝟙 _ ≫ restriction (c.ι.app k.unop) φ _ rfl = _
        rw [Category.id_comp]
        symm
        change restriction (c.ι.app j.unop) φ _ rfl ≫
          restriction (F.map f.unop) _ _ (colimitLabels_comp c φ f.unop) = _
        rw [restriction_comp]
        exact restriction_congr (c.w f.unop) _ rfl }

/-- Each cone leg is the original source restriction. -/
theorem colimitMappingCone_π (j : J) :
    (colimitMappingCone c φ).π.app (op j) = pre φ (c.ι.app j) :=
  restriction_rfl (c.ι.app j) φ

variable {c φ}

set_option backward.isDefEq.respectTransparency false in
/-- A cone of parameterized functor families gives an actual enriched cocone
with vertex the original powered target. -/
@[expose] def representedCocone (s : Cone (colimitMappingDiagram c φ)) : Cocone F where
  pt := power s.pt C
  ι :=
    { app := fun j ↦ (represent (colimitLabels c φ j) s.pt (s.π.app (op j))).val
      naturality := fun {j k} f ↦ by
        change F.map f ≫ _ = (represent (colimitLabels c φ j) s.pt (s.π.app (op j))).val ≫ 𝟙 _
        rw [Category.comp_id]
        have h := s.w f.op
        change s.π.app (op k) ≫ restriction (F.map f) _ _ (colimitLabels_comp c φ f) = s.π.app (op j) at h
        exact (represent_restriction (F.map f) (colimitLabels_comp c φ f) _).symm.trans
          (congrArg (fun m ↦ (represent (colimitLabels c φ j) s.pt m).val) h) }

set_option backward.isDefEq.respectTransparency false in
/-- Gluing preserves the prescribed object function. -/
theorem glueFixed_obj (hc : IsColimit c) (s : Cone (colimitMappingDiagram c φ)) :
    (hc.desc (representedCocone s)).obj = φ := by
  funext x
  obtain ⟨j, y, rfl⟩ := objects_jointly_surjective hc x
  have e := congrArg (fun q : F.obj j ⟶ power s.pt C ↦ q.obj y) (hc.fac (representedCocone s) j)
  exact e.trans (congrFun (represent (colimitLabels c φ j) s.pt (s.π.app (op j))).property y)

/-- Glue the actual compatible powered-target functors with their prescribed
global object function. -/
@[expose] def glueFixed (hc : IsColimit c) (s : Cone (colimitMappingDiagram c φ)) : Fixed φ s.pt :=
  ⟨hc.desc (representedCocone s), glueFixed_obj hc s⟩

/-- The glued family is obtained by applying the actual representer inverse. -/
@[expose] def glueFamily (hc : IsColimit c) (s : Cone (colimitMappingDiagram c φ)) : s.pt ⟶ space φ :=
  (represent φ s.pt).symm (glueFixed hc s)

set_option backward.isDefEq.respectTransparency false in
/-- The glued family restricts to the original member of the compatible cone. -/
theorem glueFamily_fac (hc : IsColimit c) (s : Cone (colimitMappingDiagram c φ)) (j : Jᵒᵖ) :
    glueFamily hc s ≫ (colimitMappingCone c φ).π.app j = s.π.app j := by
  apply represent_hom_ext
  change (represent (colimitLabels c φ j.unop) s.pt
    (glueFamily hc s ≫ restriction (c.ι.app j.unop) φ _ rfl)).val = _
  rw [represent_restriction, glueFamily, Equiv.apply_symm_apply]
  exact hc.fac (representedCocone s) j.unop

set_option backward.isDefEq.respectTransparency false in
/-- The actual restriction cone is limit, using only the supplied enriched
colimit. All index universes and simplicial parameters are allowed. -/
def colimitMappingConeIsLimit (hc : IsColimit c) : IsLimit (colimitMappingCone c φ) where
  lift := glueFamily hc
  fac := glueFamily_fac hc
  uniq s m hm := by
    apply represent_hom_ext
    rw [glueFamily, Equiv.apply_symm_apply]
    apply hc.hom_ext
    intro j
    rw [glueFixed, hc.fac]
    have h := hm (op j)
    change m ≫ restriction (c.ι.app j) φ _ rfl = s.π.app (op j) at h
    exact (represent_restriction (c.ι.app j) rfl m).symm.trans
      (congrArg (fun n ↦ (represent (colimitLabels c φ j) s.pt n).val) h)

end Colimit

section Pushout

variable {U V W P : SCat.{u}} {f : U ⟶ V} {g : U ⟶ W} {i : V ⟶ P} {j : W ⟶ P}

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-object space of an enriched pushout is the actual pullback of the
fixed-object spaces of its two pieces, restricting to the old shared source.
The object function on the shared source is taken from the left composite;
the pushout equation identifies it with the right composite. -/
theorem pushoutMapping_isPullback (h : IsPushout f g i j) (φ : P → C) :
    IsPullback (pre φ i) (pre φ j) (pre (φ ∘ i.obj) f)
      (restriction g (φ ∘ j.obj) ((φ ∘ i.obj) ∘ f.obj)
        (congrArg (fun q : U ⟶ P ↦ φ ∘ q.obj) h.w.symm)) := by
  have hi := IsPullback.of_isLimit_cone
    ((colimitMappingConeIsLimit (φ := φ) h.isColimit).whiskerEquivalence walkingSpanOpEquiv.symm)
  have h' : IsPullback (restriction i φ (φ ∘ i.obj) rfl) (restriction j φ (φ ∘ j.obj) rfl)
      (restriction f (φ ∘ i.obj) ((φ ∘ i.obj) ∘ f.obj) rfl)
      (restriction g (φ ∘ j.obj) ((φ ∘ i.obj) ∘ f.obj)
        (congrArg (fun q : U ⟶ P ↦ φ ∘ q.obj) h.w.symm)) := hi
  simpa only [restriction_rfl] using h'

end Pushout
end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
