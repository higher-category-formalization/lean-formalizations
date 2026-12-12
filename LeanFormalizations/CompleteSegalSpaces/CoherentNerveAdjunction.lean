module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerve
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic

/-!
# The left adjoint of the bisimplicial nerve

The left adjoint is the extension of the standard-simplex and ordinal-groupoid
weights along Yoneda, as in the proof of Riehl–Verity, *Elements of ∞-Category
Theory*, Proposition E.2.2(ii). The adjunction lives in the ambient categories
of simplicial sets and simplicial spaces.
-/

@[expose] public section

open CategoryTheory Functor MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Regard a simplicial space as a presheaf on the product of simplex categories. -/
def bisimplicialPresheafEquivalence :
    SimplicialObject SSet.{u} ≌ (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ Type u :=
  currying.trans (prodOpEquiv (D := SimplexCategory) SimplexCategory).symm.congrLeft

/-- The weights `([m], [n]) ↦ Δ[m] × I[n]` defining the coherent nerve. -/
def coherentNerveWeights : SimplexCategory × SimplexCategory ⥤ SSet.{u} :=
  externalProduct SSet.stdSimplex ordinalGroupoidNerve

/-- The ambient realization obtained by left Kan extension of the weights along Yoneda. -/
noncomputable def coherentNerveRealization : SimplicialObject SSet.{u} ⥤ SSet.{u} :=
  bisimplicialPresheafEquivalence.functor ⋙ uliftYoneda.{u}.leftKanExtension coherentNerveWeights

private abbrev restrictedNerve : SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{u} coherentNerveWeights ⋙ bisimplicialPresheafEquivalence.inverse

private noncomputable def nervePresheafSimplexEquiv (A : SSet.{u}) (m n : SimplexCategory) :
    ((coherentNerve.obj A).obj (op m)).obj (op n) ≃
      ((restrictedNerve.obj A).obj (op m)).obj (op n) :=
  (coherentNerveSimplexEquiv A m n).trans Equiv.ulift.symm

private noncomputable def nervePresheafVerticalIso (A : SSet.{u}) (m : SimplexCategory) :
    (coherentNerve.obj A).obj (op m) ≅ (restrictedNerve.obj A).obj (op m) :=
  NatIso.ofComponents (fun n ↦ (nervePresheafSimplexEquiv A m n.unop).toIso) (fun {n n'} θ ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    change ULift.up (coherentNerveSimplexEquiv A m n'.unop
      (((coherentNerve.obj A).obj (op m)).map θ.unop.op x)) =
      ULift.up ((SSet.stdSimplex.map (𝟙 m) ⊗ₘ ordinalGroupoidNerve.map θ.unop) ≫
        coherentNerveSimplexEquiv A m n.unop x)
    rw [coherentNerveSimplexEquiv_vertical, CategoryTheory.Functor.map_id, id_tensorHom])

private noncomputable def nervePresheafObjIso (A : SSet.{u}) :
    coherentNerve.obj A ≅ restrictedNerve.obj A :=
  NatIso.ofComponents (fun m ↦ nervePresheafVerticalIso A m.unop) (fun {m m'} θ ↦ by
    ext n x
    change ULift.up (coherentNerveSimplexEquiv A m'.unop n.unop
      (((coherentNerve.obj A).map θ.unop.op).app n x)) =
      ULift.up ((SSet.stdSimplex.map θ.unop ⊗ₘ ordinalGroupoidNerve.map (𝟙 n.unop)) ≫
        coherentNerveSimplexEquiv A m.unop n.unop x)
    rw [coherentNerveSimplexEquiv_horizontal, CategoryTheory.Functor.map_id, tensorHom_id])

private noncomputable def nervePresheafIso : coherentNerve.{u} ≅ restrictedNerve.{u} :=
  NatIso.ofComponents nervePresheafObjIso (fun {A B} f ↦ by
    ext m n x
    change ULift.up (coherentNerveSimplexEquiv B m.unop n.unop
      (((coherentNerve.map f).app m).app n x)) =
      ULift.up (coherentNerveSimplexEquiv A m.unop n.unop x ≫ f)
    rw [coherentNerveSimplexEquiv_map])

-- Each tested Mathlib pin uses only one of the two API calls below.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The Yoneda extension of simplicial weights is left adjoint to the restricted Yoneda functor. -/
@[no_expose]
noncomputable def simplicialWeightsYonedaAdjunction {C : Type} [SmallCategory C]
    (weights : C ⥤ SSet.{u}) :
    uliftYoneda.{u}.leftKanExtension weights ⊣ Presheaf.restrictedULiftYoneda.{u} weights := by
  -- Mathlib changed the name and made the left Kan extension argument implicit.
  first
  | exact Presheaf.restrictedULiftYonedaAdjunction.{u} (uliftYoneda.{u}.leftKanExtensionUnit weights)
  | exact Presheaf.uliftYonedaAdjunction.{u} (uliftYoneda.{u}.leftKanExtension weights)
      (uliftYoneda.{u}.leftKanExtensionUnit weights)

/-- Transposition evaluates a realized map on the generator indexed by the given simplex. -/
theorem simplicialWeightsYonedaAdjunction_homEquiv_app {C : Type} [SmallCategory C]
    (weights : C ⥤ SSet.{u}) {P : Cᵒᵖ ⥤ Type u} {X : SSet.{u}}
    (f : (uliftYoneda.{u}.leftKanExtension weights).obj P ⟶ X) {d : Cᵒᵖ} (a : P.obj d) :
    ((simplicialWeightsYonedaAdjunction weights).homEquiv P X f).app d a =
      ULift.up ((uliftYoneda.leftKanExtensionUnit weights).app d.unop ≫
        (uliftYoneda.leftKanExtension weights).map (uliftYonedaEquiv.symm a) ≫ f) := by
  apply ULift.ext
  simp [simplicialWeightsYonedaAdjunction]

/-- The Yoneda extension of the weights is left adjoint to the coherent nerve
constructed on ambient simplicial sets. -/
@[no_expose]
noncomputable def coherentNerveAdjunction : coherentNerveRealization.{u} ⊣ coherentNerve.{u} :=
  (bisimplicialPresheafEquivalence.{u}.toAdjunction.comp
    (simplicialWeightsYonedaAdjunction coherentNerveWeights.{u})).ofNatIsoRight nervePresheafIso.symm

/-- The realization sends each bisimplicial representable to its two weights. -/
noncomputable def coherentNerveRealizationRepresentableIso (m n : SimplexCategory) :
    coherentNerveRealization.{u}.obj
      (bisimplicialPresheafEquivalence.inverse.obj (uliftYoneda.{u}.obj (m, n))) ≅
        SSet.stdSimplex.obj m ⊗ ordinalGroupoidNerve.obj n :=
  (uliftYoneda.{u}.leftKanExtension coherentNerveWeights).mapIso
      (bisimplicialPresheafEquivalence.counitIso.app (uliftYoneda.{u}.obj (m, n))) ≪≫
    (asIso (uliftYoneda.{u}.leftKanExtensionUnit coherentNerveWeights)).symm.app (m, n)

noncomputable example :
    coherentNerveRealization.{0}.obj
      (bisimplicialPresheafEquivalence.inverse.obj (uliftYoneda.{0}.obj (⦋1⦌, ⦋1⦌))) ≅
        (Δ[1] : SSet.{0}) ⊗ ordinalGroupoidNerve.obj ⦋1⦌ :=
  coherentNerveRealizationRepresentableIso _ _

end LeanFormalizations.CompleteSegalSpaces
