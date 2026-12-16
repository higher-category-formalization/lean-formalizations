module

public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import Mathlib.CategoryTheory.Limits.Opposites
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Colimits of shapes and limits of sections

Cisinski, *Higher Categories and Homotopical Algebra* (2019), p. 143,
proof of Theorem 4.1.16 (ii) ⇒ (iii). The strict colimit-to-limit
comparison is independent of the right fibration assumptions used for
the homotopical part of that proof.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst whiskerRight_fst)

universe u v w

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {S X Y : SSet.{u}} (p : X ⟶ S)

private theorem restrict_family {A B K : SSet.{u}} (i : A ⟶ B) (b : B ⟶ S)
    (a : A ⟶ S) (w : i ≫ b = a) (h : K ⟶ sectionSpace p b) :
    (sectionSpaceHomEquiv p a K
      (h ≫ sectionSpaceRestriction i p b ≫ eqToHom (congrArg (sectionSpace p) w))).val =
      i ▷ K ≫ (sectionSpaceHomEquiv p b K h).val := by
  subst a
  simpa only [eqToHom_refl, Category.comp_id] using sectionSpaceHomEquiv_comp_restriction p b i h

/-- The simplicial space of lifts, contravariant in the shape over the base. -/
@[expose]
def sectionSpaceFunctor : (Over S)ᵒᵖ ⥤ SSet.{u} where
  obj A := sectionSpace p A.unop.hom
  map f := sectionSpaceRestriction f.unop.left p _ ≫
    eqToHom (congrArg (sectionSpace p) (Over.w f.unop))
  map_id A := by
    apply (sectionSpaceHomEquiv p A.unop.hom _).injective
    apply Subtype.ext
    have h := restrict_family p (𝟙 A.unop.left) _ _ (Over.w (𝟙 A.unop)) (𝟙 _)
    rw [Category.id_comp] at h
    conv_rhs at h => rw [id_whiskerRight, Category.id_comp]
    exact h
  map_comp {A B C} f g := by
    apply (sectionSpaceHomEquiv p C.unop.hom _).injective
    apply Subtype.ext
    have h (a : C.unop ⟶ A.unop) :=
      restrict_family p a.left _ _ (Over.w a) (𝟙 _)
    have h₁ := h (g.unop ≫ f.unop)
    have h₂ := restrict_family p f.unop.left _ _ (Over.w f.unop) (𝟙 _)
    rw [Category.id_comp] at h₂
    rw [Category.id_comp] at h₁
    conv_rhs at h₁ => rw [Over.comp_left, comp_whiskerRight, Category.assoc, ← h₂]
    exact h₁.trans (restrict_family p g.unop.left _ _ (Over.w g.unop) _).symm

/-- A slice arrow acts on a family by precomposition in its shape coordinate. -/
theorem sectionSpaceHomEquiv_comp_map {A B : Over S} (i : A ⟶ B) {K : SSet.{u}}
    (h : K ⟶ sectionSpace p B.hom) :
    (sectionSpaceHomEquiv p A.hom K (h ≫ (sectionSpaceFunctor p).map i.op)).val =
      i.left ▷ K ≫ (sectionSpaceHomEquiv p B.hom K h).val :=
  restrict_family p i.left _ _ (Over.w i) h

/-- The specified comparison of targets acts on every section space over the base. -/
@[expose]
def sectionSpacePostcomposeNatTrans (q : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ q = p) :
    sectionSpaceFunctor p ⟶ sectionSpaceFunctor q where
  app A := sectionSpacePostcompose p q f hf A.unop.hom
  naturality {A B} i := by
    apply (sectionSpaceHomEquiv q B.unop.hom _).injective
    apply Subtype.ext
    have h := sectionSpaceHomEquiv_comp_map p i.unop (𝟙 _)
    have k := sectionSpaceHomEquiv_comp_postcompose p q f hf A.unop.hom (𝟙 _)
    erw [Category.id_comp] at h k
    erw [sectionSpaceHomEquiv_comp_postcompose, h, sectionSpaceHomEquiv_comp_map q i.unop, k, Category.assoc]

variable {J : Type v} [Category.{w} J] {F : J ⥤ Over S}

/-- Uncurry each leg of a cone of sections, keeping the same parameter. -/
private def sectionFamilies (s : Cone (F.op ⋙ sectionSpaceFunctor p)) :
    Cocone (F ⋙ Over.forget S ⋙ tensorRight s.pt) where
  pt := X
  ι :=
    { app := fun j ↦ (sectionSpaceHomEquiv p (F.obj j).hom s.pt (s.π.app (op j))).val
      naturality := by
        intro j k a
        erw [Functor.const_obj_map, Category.comp_id]
        have h := sectionSpaceHomEquiv_comp_map p (F.map a) (s.π.app (op k))
        have w : s.π.app (op k) ≫ (sectionSpaceFunctor p).map (F.map a).op = s.π.app (op j) :=
          s.w a.op
        erw [w] at h
        exact h.symm }

variable {c : Cocone F} (hc : IsColimit c)

include hc in
private theorem sectionFamily_over (s : Cone (F.op ⋙ sectionSpaceFunctor p)) :
    (isColimitOfPreserves (Over.forget S ⋙ tensorRight s.pt) hc).desc
      (sectionFamilies p s) ≫ p = fst c.pt.left s.pt ≫ c.pt.hom := by
  let H := isColimitOfPreserves (Over.forget S ⋙ tensorRight s.pt) hc
  apply H.hom_ext
  intro j
  erw [← Category.assoc, H.fac]
  change _ = (c.ι.app j).left ▷ s.pt ≫ fst c.pt.left s.pt ≫ c.pt.hom
  have w : (c.ι.app j).left ≫ c.pt.hom = (F.obj j).hom := Over.w (c.ι.app j)
  conv_rhs => rw [← Category.assoc, whiskerRight_fst, Category.assoc, w]
  exact (sectionSpaceHomEquiv p (F.obj j).hom s.pt (s.π.app (op j))).property

/-- For any colimit of shapes over the base, the actual restriction maps
exhibit sections on the colimit as the limit of the sections. -/
def isLimit_sectionSpaceFunctor (hc : IsColimit c) :
    IsLimit ((sectionSpaceFunctor p).mapCone c.op) where
  lift s := (sectionSpaceHomEquiv p c.pt.hom s.pt).symm ⟨_, sectionFamily_over p hc s⟩
  fac s j := by
    apply (sectionSpaceHomEquiv p (F.obj j.unop).hom s.pt).injective
    apply Subtype.ext
    erw [sectionSpaceHomEquiv_comp_map p (c.ι.app j.unop), Equiv.apply_symm_apply]
    exact (isColimitOfPreserves (Over.forget S ⋙ tensorRight s.pt) hc).fac
      (sectionFamilies p s) j.unop
  uniq s m hm := by
    apply (sectionSpaceHomEquiv p c.pt.hom s.pt).injective
    apply Subtype.ext
    rw [Equiv.apply_symm_apply]
    let H := isColimitOfPreserves (Over.forget S ⋙ tensorRight s.pt) hc
    apply H.hom_ext
    intro j
    erw [H.fac]
    have h := sectionSpaceHomEquiv_comp_map p (c.ι.app j) m
    erw [hm (op j)] at h
    exact h.symm

end

end LeanFormalizations.Quasicategories
