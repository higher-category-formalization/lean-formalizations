module

public import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Representable equivalences in the homotopy 2-category

Riehl–Verity, *Elements of ∞-Category Theory*, Theorem 1.4.7(i) ⇒ (ii).
Postcomposition with a representable equivalence induces equivalences of
ordinary homotopy categories. Lift the identity at the target to obtain an
inverse and an invertible counit. At the source lift the whiskered counit
by full faithfulness. This gives the objectwise comparison used in 10.3.1.
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory
open scoped Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B : C}

/-- The original morphism as a 1-cell of the homotopy 2-category. -/
abbrev ofHom (f : A ⟶ B) : of A ⟶ of B := f

/-- Compare a hom-category of the homotopy 2-category with the homotopy
category of the simplicial hom, acting on 2-cells by `twoCellEquiv`. -/
def homFunctor (X Y : C) : (of X ⟶ of Y) ⥤ (sHom X Y).HomotopyCategory where
  obj f := SSet.HomotopyCategory.mk (homEquiv' X Y f)
  map α := twoCellEquiv α
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every vertex of the simplicial hom is the image of a 1-cell, and
`twoCellEquiv` identifies the morphisms between each pair. -/
instance homFunctor_isEquivalence (X Y : C) : (homFunctor X Y).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h ↦ twoCellEquiv.injective h⟩
  full := ⟨fun {_ _} α ↦ ⟨twoCellEquiv.symm α, rfl⟩⟩
  essSurj := ⟨fun Z ↦ by
    obtain ⟨z, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective Z
    obtain ⟨f, rfl⟩ := (homEquiv' X Y).surjective z
    exact ⟨ofHom f, ⟨Iso.refl _⟩⟩⟩

/-- Postcomposition on the homotopy category of a native representable,
using the original 1-cells and 2-cells as its domain. -/
def postcomposition (T : C) (f : A ⟶ B) : (of T ⟶ of A) ⥤ (sHom T B).HomotopyCategory :=
  homFunctor T A ⋙ SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} T).map f)

open MonoidalCategory in
/-- Postcomposition sends a 1-cell to its actual composite with `f`. -/
theorem postcomposition_obj (T : C) (f : A ⟶ B) (g : of T ⟶ of A) :
    (postcomposition T f).obj g = (homFunctor T B).obj (g ≫ ofHom f) := by
  let g' : T ⟶ A := g
  have h : eHomEquiv SSet.{v} g' ≫ eHomWhiskerLeft SSet.{v} T f =
      eHomEquiv SSet.{v} (g' ≫ f) := by
    unfold eHomWhiskerLeft
    rw [eHomEquiv_comp, unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]
  exact congrArg (fun a ↦ SSet.HomotopyCategory.mk ((sHom T B).unitHomEquiv a)) h

open scoped Bicategory in
/-- The comparison on 2-cells is the actual right whiskering by `f`,
transported along the endpoint equalities of `postcomposition_obj`. -/
theorem postcomposition_map (T : C) [SSet.Quasicategory (sHom T A)] (f : A ⟶ B)
    {g g' : of T ⟶ of A} (α : g ⟶ g') :
    (homFunctor T B).map (α ▷ ofHom f) =
      eqToHom (postcomposition_obj T f g).symm ≫ (postcomposition T f).map α ≫
        eqToHom (postcomposition_obj T f g') := by
  have h : CatEnriched.hComp (CatEnrichedOrdinary.Hom.base α)
      (𝟙 (CatEnrichedOrdinary.homEquiv (ofHom f))) = (postcomposition T f).map α := by
    obtain ⟨e, he⟩ := exists_edge α
    change CatEnriched.hComp (twoCellEquiv α)
      (𝟙 (CatEnrichedOrdinary.homEquiv (ofHom f))) =
        (SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} T).map f)).map (twoCellEquiv α)
    rw [← he]
    -- Horizontal composition pairs the representing edge with the degenerate
    -- edge at f. Naturality along σ₀ identifies this with the constant family.
    let d := (SSet.Edge.id (homEquiv' A B f)).toTruncated
    let k := (e.toTruncated.tensor d).map ((SSet.truncation 2).map (sHomComp T A B))
    change SSet.HomotopyCategory.homMk (SSet.Edge.ofTruncated (X := sHom T B) k) =
      SSet.HomotopyCategory.homMk (e.map ((eCoyoneda SSet.{v} T).map f))
    apply congrArg SSet.HomotopyCategory.homMk
    apply SSet.Edge.ext
    have hσ := NatTrans.naturality_apply (eHomEquiv SSet.{v} f)
      (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
    exact congrArg (fun y ↦ (sHomComp T A B).app (Opposite.op ⦋1⦌) (e.edge, y)) hσ.symm
  exact congrArg (fun a ↦ eqToHom (postcomposition_obj T f g).symm ≫ a ≫
    eqToHom (postcomposition_obj T f g')) h

/-- The native bicategorical functor of postcomposition agrees on objects
and 2-cells with the one induced by the simplicial representable. -/
theorem postcomp_comp_homFunctor (T : C) [SSet.Quasicategory (sHom T A)] (f : A ⟶ B) :
    Bicategory.postcomp (of T) (ofHom f) ⋙ homFunctor T B = postcomposition T f := by
  refine CategoryTheory.Functor.ext (fun g ↦ (postcomposition_obj T f g).symm) ?_
  intro g g' α
  exact postcomposition_map T f α

/-- Postcomposition with a representable equivalence induces an equivalence
on the homotopy category of each functor space. -/
theorem isEquivalence_postcomposition (K : InfinityCosmos C) {f : A ⟶ B}
    (hf : IsRepresentableEquivalence f) (T : C) : (postcomposition T f).IsEquivalence := by
  let F : (sHom T A).HomotopyCategory ⥤ (sHom T B).HomotopyCategory :=
    SSet.mapHomotopyCategory ((eCoyoneda SSet.{v} T).map f)
  let := K.functorSpaceQuasicategory T A
  let := K.functorSpaceQuasicategory T B
  let : F.IsEquivalence := SSet.isEquivalence_hoFunctor_map_of_categoricalEquivalences (hf T)
  exact Functor.isEquivalence_trans (homFunctor T A) F

/-- Postcomposition by the original 1-cell is an equivalence between the
actual hom-categories of the homotopy 2-category. -/
theorem isEquivalence_postcomp (K : InfinityCosmos C) {f : A ⟶ B}
    (hf : IsRepresentableEquivalence f) (T : C) :
    (Bicategory.postcomp (of T) (ofHom f)).IsEquivalence := by
  let := K.functorSpaceQuasicategory T A
  have : (Bicategory.postcomp (of T) (ofHom f) ⋙ homFunctor T B).IsEquivalence := by
    rw [postcomp_comp_homFunctor]
    exact isEquivalence_postcomposition K hf T
  exact Functor.isEquivalence_of_comp_right _ (homFunctor T B)

open scoped Bicategory in
/-- A representable equivalence gives an adjoint equivalence of the homotopy
2-category, with the given 1-cell as its forward map (Theorem 1.4.7(i) ⇒ (ii)). -/
def equivalenceOfRepresentableEquivalence (K : InfinityCosmos C) {f : A ⟶ B}
    (hf : IsRepresentableEquivalence f) : Bicategory.Equivalence (of A) (of B) := by
  let := isEquivalence_postcomp K hf B
  let := isEquivalence_postcomp K hf A
  let G := Bicategory.postcomp (of B) (ofHom f)
  let g := G.objPreimage (𝟙 (of B))
  let ε : g ≫ ofHom f ≅ 𝟙 (of B) := G.objObjPreimageIso (𝟙 (of B))
  let θ : (ofHom f ≫ g) ≫ ofHom f ≅ 𝟙 (of A) ≫ ofHom f :=
    (α_ (ofHom f) g (ofHom f)) ≪≫ Bicategory.whiskerLeftIso (ofHom f) ε ≪≫
      (ρ_ (ofHom f)) ≪≫ (λ_ (ofHom f)).symm
  let η : 𝟙 (of A) ≅ ofHom f ≫ g :=
    (Bicategory.postcomp (of A) (ofHom f)).preimageIso θ.symm
  exact Bicategory.Equivalence.mkOfAdjointifyCounit η ε

/-- Adjointification retains the original forward 1-cell. -/
theorem equivalenceOfRepresentableEquivalence_hom (K : InfinityCosmos C) {f : A ⟶ B}
    (hf : IsRepresentableEquivalence f) :
    (equivalenceOfRepresentableEquivalence K hf).hom = ofHom f := rfl

/-- The inverse has invertible 2-cells with the literal unit and counit
boundaries in the homotopy 2-category. -/
theorem exists_inverse_of_representableEquivalence (K : InfinityCosmos C) {f : A ⟶ B}
    (hf : IsRepresentableEquivalence f) :
    ∃ g : of B ⟶ of A, Nonempty (𝟙 (of A) ≅ ofHom f ≫ g) ∧
      Nonempty (g ≫ ofHom f ≅ 𝟙 (of B)) :=
  let e := equivalenceOfRepresentableEquivalence K hf
  ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

/-- In particular, the object map of a cosmological biequivalence is
essentially surjective up to equivalence in the homotopy 2-category,
the object condition of Proposition 10.3.1. -/
theorem essSurj_of_isBiequivalence {D : Type w} [Category.{v} D] [SimplicialCategory D]
    {K : InfinityCosmos C} {L : InfinityCosmos D} {F : CosmologicalFunctor K L}
    (hF : F.IsBiequivalence) (Y : D) :
    ∃ X : C, Nonempty
      (Bicategory.Equivalence (of ((underlyingFunctor F.enriched).obj X)) (of Y)) := by
  obtain ⟨X, f, hf⟩ := hF.essSurj Y
  exact ⟨X, ⟨equivalenceOfRepresentableEquivalence L hf⟩⟩

-- The walking isomorphism projects to a point by a map that identifies
-- its distinct vertices. This very map is the forward 1-cell, and both
-- invertible 2-cells have the required boundaries.
open SSet in
example :
    let X : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let Y : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let f : X ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
    ¬ IsIso f ∧ ∃ e : Bicategory.Equivalence (of X) (of Y),
      e.hom = ofHom f ∧ Nonempty (𝟙 (of X) ≅ ofHom f ≫ e.inv) ∧
        Nonempty (e.inv ≫ ofHom f ≅ 𝟙 (of Y)) := by
  intro X Y f
  constructor
  · intro h
    let p := (ObjectProperty.ι Quasicategory).map f
    have hinj : Function.Injective (p.app (Opposite.op ⦋0⦌)) :=
      (mono_iff_injective _).mp inferInstance
    have he : p.app _ coherentIso.x₀ = p.app _ coherentIso.x₁ := by
      apply yonedaEquiv.symm.injective
      exact terminal.hom_ext _ _
    exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (v.obj 0)) (hinj he))
  · have hf : IsRepresentableEquivalence f :=
      (QCat.categoricalEquivalences_iff_representable f).1
        (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
    let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hf
    exact ⟨e, rfl, ⟨e.unit⟩, ⟨e.counit⟩⟩

-- At an arbitrary complete Segal space the forward 1-cell is exactly
-- the chosen comparison from the coherent nerve of its zero row.
open CompleteSegalSpaces in
example (X : CompleteSegalSpace.{u}) :
    ∃ e : Bicategory.Equivalence (of (coherentNerveOnQCat.obj
        (rowZeroOnCompleteSegalSpaces.obj X))) (of X),
      e.hom = ofHom (coherentNerveRowZeroComparison X) :=
  ⟨equivalenceOfRepresentableEquivalence completeSegalSpaceInfinityCosmos
    (isRepresentableEquivalence_coherentNerveRowZeroComparison X), rfl⟩

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
