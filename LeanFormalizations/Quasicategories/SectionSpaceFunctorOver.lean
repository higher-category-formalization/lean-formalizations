module

public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-! For a fixed base diagram, actual strict section spaces are a functor in
the coefficient object in the slice. This retains actual simplicial maps and
does not require coefficient objects to be fibrations. -/

public section

open CategoryTheory

universe u

namespace LeanFormalizations.Quasicategories

/-- On actual section families, postcomposition by the identity does nothing. -/
@[simp]
theorem sectionSpacePostcompose_id {A X Y : SSet.{u}}
    (p : X ⟶ Y) (g : A ⟶ Y) :
    sectionSpacePostcompose p p (𝟙 X) (Category.id_comp p) g = 𝟙 (sectionSpace p g) := by
  apply (sectionSpaceHomEquiv p g (sectionSpace p g)).injective
  apply Subtype.ext
  have h := sectionSpaceHomEquiv_comp_postcompose p p (𝟙 X) (Category.id_comp p) g
    (𝟙 (sectionSpace p g))
  simpa only [Category.id_comp, Category.comp_id] using h

/-- The map associated to the composite of coefficient maps is the composite
of the actual section-space maps. The equality proof of lying over the base
can be arbitrary. -/
theorem sectionSpacePostcompose_comp {A X X' X'' Y : SSet.{u}}
    (p : X ⟶ Y) (q : X' ⟶ Y) (r : X'' ⟶ Y)
    (f : X ⟶ X') (k : X' ⟶ X'') (hf : f ≫ q = p) (hk : k ≫ r = q)
    (hfk : (f ≫ k) ≫ r = p) (g : A ⟶ Y) :
    sectionSpacePostcompose p q f hf g ≫ sectionSpacePostcompose q r k hk g =
      sectionSpacePostcompose p r (f ≫ k) hfk g := by
  apply (sectionSpaceHomEquiv r g (sectionSpace p g)).injective
  apply Subtype.ext
  have hfam := sectionSpaceHomEquiv_comp_postcompose p q f hf g (𝟙 (sectionSpace p g))
  have htotal := sectionSpaceHomEquiv_comp_postcompose p r (f ≫ k) hfk g
    (𝟙 (sectionSpace p g))
  rw [Category.id_comp] at hfam htotal
  rw [sectionSpaceHomEquiv_comp_postcompose q r k hk, hfam, htotal, Category.assoc]

/-- Sections over a fixed diagram, covariant in the coefficient morphism. -/
@[expose] noncomputable def strictSectionSpaceFunctor {A Y : SSet.{u}} (g : A ⟶ Y) :
    Over Y ⥤ SSet.{u} where
  obj p := sectionSpace p.hom g
  map {p q} f := sectionSpacePostcompose p.hom q.hom f.left (Over.w f) g
  map_id p := sectionSpacePostcompose_id p.hom g
  map_comp {p q r} f k :=
    (sectionSpacePostcompose_comp p.hom q.hom r.hom f.left k.left (Over.w f) (Over.w k)
      (Over.w (f ≫ k)) g).symm

/-- The functor is implemented by the actual map of sections, not by a chosen
map out of an abstractly equivalent section object. -/
theorem strictSectionSpaceFunctor_map {A Y : SSet.{u}} (g : A ⟶ Y)
    {p q : Over Y} (f : p ⟶ q) :
    (strictSectionSpaceFunctor g).map f = sectionSpacePostcompose p.hom q.hom f.left
      (Over.w f) g :=
  rfl

#print axioms strictSectionSpaceFunctor

end LeanFormalizations.Quasicategories
