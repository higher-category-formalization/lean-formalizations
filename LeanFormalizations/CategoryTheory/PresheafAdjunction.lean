module

public import Mathlib.CategoryTheory.Limits.Presheaf

/-!
# Presheaf extensions by colimits and their adjunctions

Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 1.1.10,
Remark 1.1.11, and Corollary 1.1.12 (printed pp. 5–6):
<https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=21>.

The one stock pointwise Kan extension provides the actual U_!, the
normalized extension comparison, and the right adjoint of actual
colimit-preserving F. Same-level lifted Yoneda is transported to ordinary
Yoneda. The restriction abbreviation is transparent; its specialization
agrees definitionally with the previously verified restrictedYoneda.
Uses Mathlib's presheaf API (Bhavik Mehta and Joël Riou, Apache-2.0).
-/

public section

noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite

namespace LeanFormalizations.CisinskiPresheafExtension

universe u v
variable {A : Type u} [SmallCategory A] {C : Type v} [Category.{u} C]

/-- The actual U-star, unlifted presheaves of Hom from U(a). -/
abbrev restriction (U : A ⥤ C) : C ⥤ (Aᵒᵖ ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj U.op

variable [HasColimitsOfSize.{u,u} C]

/-- The small pointwise left Kan extension, supplied by the source size assumptions. -/
abbrev extension (U : A ⥤ C) : (Aᵒᵖ ⥤ Type u) ⥤ C :=
  (uliftYoneda.{u} (C := A)).leftKanExtension U

private def liftedAdjunction (U : A ⥤ C) :
    extension U ⊣ Presheaf.restrictedULiftYoneda.{u} U :=
  Presheaf.uliftYonedaAdjunction.{u} _ ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U)

private def rightComparison (U : A ⥤ C) :
    Presheaf.restrictedULiftYoneda.{u} U ≅ restriction U :=
  Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u} (C := C))
    ((Functor.whiskeringLeft _ _ _).obj U.op)

/-- Cisinski 1.1.10: actual U_! left adjoint to the literal U^*. -/
def adjunction (U : A ⥤ C) : extension U ⊣ restriction U :=
  (liftedAdjunction U).ofNatIsoRight (rightComparison U)

theorem hasLeftAdjoint (U : A ⥤ C) : (restriction U).IsRightAdjoint :=
  ⟨_, ⟨adjunction U⟩⟩

/-- The original natural isomorphism U(a) ≅ U_!(h_a). -/
@[expose]
def representableIso (U : A ⥤ C) : U ≅ yoneda ⋙ extension U :=
  asIso ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U) ≪≫
    Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u} (C := A)) (extension U)

private theorem liftedYonedaEquiv_identity (a : A) :
    (uliftYonedaEquiv.{u} (X := a) (F := yoneda.obj a)).symm (𝟙 a) =
      (uliftYonedaIsoYoneda.{u} (C := A)).hom.app a := by
  apply (uliftYonedaEquiv.{u} (X := a) (F := yoneda.obj a)).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- The actual hom-bijection is induced by the representable comparison.
This is the normalization, not an arbitrary isomorphism of objects. -/
theorem representable_homEquiv (U : A ⥤ C) (a : A) {Y : C}
    (f : (extension U).obj (yoneda.obj a) ⟶ Y) :
    yonedaEquiv ((adjunction U).homEquiv (yoneda.obj a) Y f) =
      (representableIso U).hom.app a ≫ f := by
  rw [adjunction, Adjunction.homEquiv_ofNatIsoRight_apply, yonedaEquiv_apply]
  change (((liftedAdjunction U).homEquiv (yoneda.obj a) Y f).app (op a) (𝟙 a)).down = _
  rw [liftedAdjunction, Presheaf.uliftYonedaAdjunction_homEquiv_app]
  change ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U).app a ≫
      (extension U).map (uliftYonedaEquiv.{u}.symm (𝟙 a)) ≫ f = _
  rw [liftedYonedaEquiv_identity]
  change _ = (((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U).app a ≫
      (extension U).map ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a)) ≫ f
  rw [Category.assoc]

/-- Uniqueness under the source's specified hom-bijection condition. -/
theorem representableIso_unique (U : A ⥤ C) (e : U ≅ yoneda ⋙ extension U)
    (h : ∀ (a : A) (Y : C) (f : (extension U).obj (yoneda.obj a) ⟶ Y),
      yonedaEquiv ((adjunction U).homEquiv (yoneda.obj a) Y f) =
        e.hom.app a ≫ f) :
    e = representableIso U := by
  apply Iso.ext
  ext a
  calc
    e.hom.app a = e.hom.app a ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = (representableIso U).hom.app a ≫ 𝟙 _ :=
      (h a _ (𝟙 _)).symm.trans (representable_homEquiv U a (𝟙 _))
    _ = (representableIso U).hom.app a := Category.comp_id _

end LeanFormalizations.CisinskiPresheafExtension

namespace LeanFormalizations.CisinskiPresheafExtensionUniqueness

universe u v
variable {A : Type u} [SmallCategory A] {C : Type v} [Category.{u} C]
variable [HasColimitsOfSize.{u,u} C]

private def liftedInputIso (U : A ⥤ C) (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (e : U ≅ yoneda ⋙ F) : U ≅ uliftYoneda.{u} ⋙ F :=
  e ≪≫ Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u} (C := A)).symm F

/-- The actual Kan extension comparison to the supplied functor, along
the specified representable identification. -/
def comparisonHom (U : A ⥤ C) (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (e : U ≅ yoneda ⋙ F) :
    (uliftYoneda.{u} (C := A)).leftKanExtension U ⟶ F :=
  Functor.descOfIsLeftKanExtension _
    ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U) F (liftedInputIso U F e).hom

theorem comparisonHom_lifted (U : A ⥤ C) (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (e : U ≅ yoneda ⋙ F) (a : A) :
    ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U).app a ≫
        (comparisonHom U F e).app (uliftYoneda.{u}.obj a) =
      e.hom.app a ≫ F.map ((uliftYonedaIsoYoneda.{u} (C := A)).inv.app a) := by
  change _ = (liftedInputIso U F e).hom.app a
  exact Functor.descOfIsLeftKanExtension_fac_app _
    ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U) F (liftedInputIso U F e).hom a

/-- Cisinski 1.1.11 in the form of an arbitrary specified extension:
the actual colimit-preserving F is canonically isomorphic to U_!. -/
def comparisonIso (U : A ⥤ C) (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (e : U ≅ yoneda ⋙ F) [PreservesColimitsOfSize.{u,u} F] :
    (uliftYoneda.{u} (C := A)).leftKanExtension U ≅ F := by
  let e' := liftedInputIso U F e
  let α := (uliftYoneda.{u} (C := A)).leftKanExtensionUnit U
  letI : F.IsLeftKanExtension e'.hom :=
    Presheaf.isLeftKanExtension_of_preservesColimits.{u} F e'
  have hcomm : α ≫ Functor.whiskerLeft (uliftYoneda.{u} (C := A))
      (comparisonHom U F e) = e'.hom := by
    ext a
    exact comparisonHom_lifted U F e a
  letI : IsIso (comparisonHom U F e) :=
    (Functor.isLeftKanExtension_iff_isIso (comparisonHom U F e) α e'.hom hcomm).1
      inferInstance
  exact asIso (comparisonHom U F e)

/-- Normalization on literal ordinary representables. The first two factors
are the actual map U(a) → U_!(h_a), as in 1.1.10. -/
theorem comparisonIso_normalized (U : A ⥤ C) (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (e : U ≅ yoneda ⋙ F) [PreservesColimitsOfSize.{u,u} F] (a : A) :
    ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U).app a ≫
      ((uliftYoneda.{u} (C := A)).leftKanExtension U).map
        ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a) ≫
      (comparisonIso U F e).hom.app (yoneda.obj a) = e.hom.app a := by
  rw [(comparisonIso U F e).hom.naturality
    ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a), ← Category.assoc]
  change (_ ≫ (comparisonHom U F e).app _) ≫ F.map _ = _
  rw [comparisonHom_lifted U F e a, Category.assoc, ← Functor.map_comp]
  simp

/-- The source condition on ordinary representables characterizes even the
natural transformation, not merely its isomorphism class. -/
theorem normalized_unique (U : A ⥤ C) (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (e : U ≅ yoneda ⋙ F) [PreservesColimitsOfSize.{u,u} F]
    (δ : (uliftYoneda.{u} (C := A)).leftKanExtension U ⟶ F)
    (hδ : ∀ a : A, ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U).app a ≫
        ((uliftYoneda.{u} (C := A)).leftKanExtension U).map
          ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a) ≫ δ.app (yoneda.obj a) =
        e.hom.app a) :
    δ = (comparisonIso U F e).hom := by
  apply Functor.hom_ext_of_isLeftKanExtension _
    ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U)
  ext a
  change _ ≫ δ.app (uliftYoneda.{u}.obj a) =
    _ ≫ (comparisonHom U F e).app (uliftYoneda.{u}.obj a)
  calc
    _ = ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U).app a ≫
        ((uliftYoneda.{u} (C := A)).leftKanExtension U).map
          ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a) ≫
        δ.app (yoneda.obj a) ≫ F.map ((uliftYonedaIsoYoneda.{u} (C := A)).inv.app a) := by
      rw [δ.naturality_assoc ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a),
        ← Functor.map_comp]
      simp
    _ = e.hom.app a ≫ F.map ((uliftYonedaIsoYoneda.{u} (C := A)).inv.app a) := by
      simpa only [Category.assoc] using congrArg
        (fun k : U.obj a ⟶ F.obj (yoneda.obj a) =>
          k ≫ F.map ((uliftYonedaIsoYoneda.{u} (C := A)).inv.app a)) (hδ a)
    _ = _ := (comparisonHom_lifted U F e a).symm


/-- In particular the natural isomorphism with this normalization is unique. -/
theorem normalized_iso_unique (U : A ⥤ C) (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (e : U ≅ yoneda ⋙ F) [PreservesColimitsOfSize.{u,u} F]
    (δ : (uliftYoneda.{u} (C := A)).leftKanExtension U ≅ F)
    (hδ : ∀ a : A, ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit U).app a ≫
        ((uliftYoneda.{u} (C := A)).leftKanExtension U).map
          ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a) ≫ δ.hom.app (yoneda.obj a) =
        e.hom.app a) :
    δ = comparisonIso U F e :=
  Iso.ext (normalized_unique U F e δ.hom hδ)

/-- The canonical comparison for U = h followed by F, as printed. -/
@[expose]
def canonicalExtensionIso (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    [PreservesColimitsOfSize.{u,u} F] :
    (uliftYoneda.{u} (C := A)).leftKanExtension (yoneda ⋙ F) ≅ F :=
  comparisonIso (yoneda ⋙ F) F (Iso.refl _)

theorem canonicalExtensionIso_normalized (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    [PreservesColimitsOfSize.{u,u} F] (a : A) :
    ((uliftYoneda.{u} (C := A)).leftKanExtensionUnit (yoneda ⋙ F)).app a ≫
      ((uliftYoneda.{u} (C := A)).leftKanExtension (yoneda ⋙ F)).map
        ((uliftYonedaIsoYoneda.{u} (C := A)).hom.app a) ≫
      (canonicalExtensionIso F).hom.app (yoneda.obj a) = 𝟙 (F.obj (yoneda.obj a)) := by
  exact comparisonIso_normalized (yoneda ⋙ F) F (Iso.refl _) a

/-- The printed special case: the identity is canonically the extension of h. -/
def yonedaExtensionIdentity (A : Type u) [SmallCategory A] :
    (uliftYoneda.{u} (C := A)).leftKanExtension (yoneda (C := A)) ≅
      𝟭 (Aᵒᵖ ⥤ Type u) :=
  comparisonIso (yoneda (C := A)) (𝟭 _) (Functor.rightUnitor _).symm

end LeanFormalizations.CisinskiPresheafExtensionUniqueness

namespace LeanFormalizations.CisinskiPresheafAdjunction

universe u v
variable {A : Type u} [SmallCategory A] {C : Type v} [Category.{u} C]

/-- The literal evaluation-at-yoneda-composite presheaf, with no ULift
in the exported functor. -/
@[expose]
def restrictedYoneda (F : (Aᵒᵖ ⥤ Type u) ⥤ C) :
    C ⥤ (Aᵒᵖ ⥤ Type u) :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (yoneda ⋙ F).op

/-- CIS 1.1.12, with only the source's small-colimit hypotheses.
The object universe of C is independent of u. No pointwise Kan
extension hypothesis is assumed. -/
def originalAdjunction (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    [HasColimitsOfSize.{u,u} C] [PreservesColimitsOfSize.{u,u} F] :
    F ⊣ restrictedYoneda F := by
  let e : (yoneda ⋙ F) ≅ (uliftYoneda.{u} ⋙ F) :=
    Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u} (C := A)).symm F
  letI : (uliftYoneda.{u} (C := A)).HasPointwiseLeftKanExtension (yoneda ⋙ F) :=
    inferInstance
  letI : F.IsLeftKanExtension e.hom :=
    Presheaf.isLeftKanExtension_of_preservesColimits.{u} F e
  exact (Presheaf.uliftYonedaAdjunction.{u} F e.hom).ofNatIsoRight
    (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u} (C := C))
      ((Functor.whiskeringLeft _ _ _).obj (yoneda ⋙ F).op))

theorem hasRightAdjoint (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    [HasColimitsOfSize.{u,u} C] [PreservesColimitsOfSize.{u,u} F] :
    F.IsLeftAdjoint :=
  ⟨_, ⟨originalAdjunction F⟩⟩

/-- The right adjoint has the original pointwise Hom, not merely
an unspecified isomorphic object. -/
theorem restrictedYoneda_obj_obj (F : (Aᵒᵖ ⥤ Type u) ⥤ C)
    (Y : C) (a : A) :
    ((restrictedYoneda F).obj Y).obj (op a) = (F.obj (yoneda.obj a) ⟶ Y) :=
  rfl

end LeanFormalizations.CisinskiPresheafAdjunction
