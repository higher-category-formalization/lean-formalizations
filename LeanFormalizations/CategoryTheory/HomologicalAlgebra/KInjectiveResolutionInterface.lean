module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Whiskering

public section

open CategoryTheory DerivedCategory

namespace LeanFormalizations.HomologicalAlgebra

universe w v u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The precise sufficient input from the unbounded resolution theorem. -/
@[expose] def HasKInjectiveResolutions (C : Type u) [Category.{v} C] [Abelian C] : Prop :=
  ∀ K : CochainComplex C ℤ,
    ∃ (I : CochainComplex C ℤ) (_ : I.IsKInjective) (f : K ⟶ I), QuasiIso f

/-- A representative in the localized K-injective subcategory suffices,
and any such representative comes from an actual cochain quasi-isomorphism. -/
theorem hasKInjectiveResolutions_iff_isoCover :
    HasKInjectiveResolutions C ↔
      ∀ A : DerivedCategory C,
        ∃ (I : CochainComplex C ℤ) (_ : I.IsKInjective), Nonempty (Q.obj I ≅ A) := by
  constructor
  · intro h A
    obtain ⟨I, hI, f, hf⟩ := h (Q.objPreimage A)
    let := hf
    exact ⟨I, hI, ⟨(asIso (Q.map f)).symm ≪≫ Q.objObjPreimageIso A⟩⟩
  · intro h K
    obtain ⟨I, hI, ⟨e⟩⟩ := h (Q.obj K)
    let := hI
    let q := HomotopyCategory.quotient C (.up ℤ)
    let α : Qh.obj (q.obj K) ≅ Qh.obj (q.obj I) :=
      (quotientCompQhIso C).app K ≪≫ e.symm ≪≫ ((quotientCompQhIso C).app I).symm
    obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective (q.obj K) I).surjective α.hom
    obtain ⟨f, rfl⟩ := q.map_surjective g
    refine ⟨I, hI, f, (isIso_Q_map_iff_quasiIso C f).mp ?_⟩
    have : IsIso (Qh.map (q.map f)) := hg.symm ▸ inferInstanceAs (IsIso α.hom)
    exact IsIso.of_isIso_fac_left (quotientCompQhIso_hom_naturality f).symm

/-- A representability proof on each K-injective model extends globally once the
resolution input holds. The model-specific Hom computation is an explicit input. -/
theorem isLeftAdjoint_of_KInjective_models {D : Type u'} [Category.{w} D]
    (F : D ⥤ DerivedCategory C) (h : HasKInjectiveResolutions C)
    (models : ∀ (I : CochainComplex C ℤ) (_ : I.IsKInjective),
      F.rightAdjointObjIsDefined (Q.obj I)) : F.IsLeftAdjoint := by
  apply Functor.isLeftAdjoint_of_rightAdjointObjIsDefined_eq_top
  ext A
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  obtain ⟨I, hI, ⟨e⟩⟩ := hasKInjectiveResolutions_iff_isoCover.mp h A
  let : (F.op ⋙ yoneda.obj (Q.obj I)).IsRepresentable := models I hI
  exact ((F.op ⋙ yoneda.obj (Q.obj I)).representableBy.ofIso
    (Functor.isoWhiskerLeft F.op (yoneda.mapIso e))).isRepresentable

#print axioms hasKInjectiveResolutions_iff_isoCover
#print axioms isLeftAdjoint_of_KInjective_models

end LeanFormalizations.HomologicalAlgebra
