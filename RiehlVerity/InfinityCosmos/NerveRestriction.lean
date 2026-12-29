module

public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
public import RiehlVerity.InfinityCosmos.DiagramRestrictionAdjunction
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryBinaryProduct
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Restriction along an adjunction of ordinary categories

Riehl–Verity, *Elements*, [Exercise 2.1.i][rv]. A natural transformation
gives an edge between nerve maps by evaluating its functor-category nerve
simplex against the source. This constructs the nerve as a strict 2-functor
into the homotopy 2-category of quasicategories.

For each object A, the contravariant cotensor action restricts first to
quasicategories and then along this nerve. Only 1-cells reverse. Applying
the existing restriction adjunction to the image of an ordinary adjunction
gives the two actual restriction maps in the required order.

[rv]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=60

Uses Mathlib's [ordinary nerve and edge composition][nerve] and
[adjunctions in Cat][cat] by Joël Riou, [opposite bicategories][op]
and [strict pseudofunctors][strict] by Calle Sönne, and the
[homotopy category][ho] by Mario Carneiro, Emily Riehl and Joël Riou.
The regression uses [Galois connections][gc] by Stephen Morgan,
Kim Morrison, Johannes Hölzl and Reid Barton. Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.

[nerve]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L55-L224
[cat]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Cat.lean#L38-L42
[op]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Opposites.lean#L48-L166
[strict]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/StrictPseudofunctor.lean#L134-L169
[ho]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L573-L580
[gc]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/GaloisConnection.lean#L30-L40
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory Opposite
open scoped Simplicial Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.NerveRestriction

open HomotopyTwoCategory

noncomputable section

variable {I J L : Type v} [SmallCategory I] [SmallCategory J] [SmallCategory L]

/-- Evaluate two strings of the same length termwise, including the arrows between terms. -/
def nerveEvaluation (I J : Type v) [SmallCategory I] [SmallCategory J] :
    nerve I ⊗ nerve (I ⥤ J) ⟶ nerve J where
  app _ := ↾fun p ↦ (p.1.prod' p.2) ⋙ evaluationUncurried I J
  naturality _ _ _ := rfl

/-- The simplicial map from the nerve of the functor category to the function space. -/
def nerveHom (I J : Type v) [SmallCategory I] [SmallCategory J] :
    nerve (I ⥤ J) ⟶ sHom (nerve I) (nerve J) :=
  curry (nerveEvaluation I J)

set_option backward.isDefEq.respectTransparency false in
/-- The vertex associated to an ordinary functor is its usual nerve map. -/
theorem nerveHom_obj (f : I ⥤ J) :
    (nerveHom I J).app (op ⦋0⦌) (nerveEquiv.symm f) = homEquiv' _ _ (nerveMap f) := by
  apply Functor.functorHom_ext
  intro d α
  ext x
  refine Functor.hext ?_ ?_
  · intro
    rfl
  intro i j u
  apply heq_of_eq
  change f.map (x.map u) ≫ 𝟙 _ = f.map (x.map u)
  rw [Category.comp_id]

open SSet

/-- The edge between the actual nerve maps associated to a natural transformation. -/
def nerveEdge {f g : I ⥤ J} (η : f ⟶ g) :
    (sHom (nerve I) (nerve J)).Edge (homEquiv' _ _ (nerveMap f)) (homEquiv' _ _ (nerveMap g)) where
  edge := (nerveHom I J).app _ (nerve.edgeMk η).edge
  src_eq := ((nerve.edgeMk η).map (nerveHom I J)).src_eq.trans (nerveHom_obj f)
  tgt_eq := ((nerve.edgeMk η).map (nerveHom I J)).tgt_eq.trans (nerveHom_obj g)

/-- The homotopy class of the natural transformation in the simplicial weight category. -/
def nerveCell {f g : I ⥤ J} (η : f ⟶ g) :
    ofHom (nerveMap f) ⟶ ofHom (nerveMap g) :=
  twoCellEquiv.symm (HomotopyCategory.homMk (nerveEdge η))

/-- Identity transformations give degenerate edges. -/
theorem nerveCell_id (f : I ⥤ J) : nerveCell (𝟙 f) = 𝟙 (ofHom (nerveMap f)) := by
  have h : nerveEdge (𝟙 f) = .id _ := by
    apply Edge.ext
    change (nerveHom I J).app _ (nerve.edgeMk (𝟙 f)).edge = _
    rw [nerve.edgeMk_id]
    change (nerveHom I J).app _ ((nerve (I ⥤ J)).σ 0 (nerveEquiv.symm f)) =
      (sHom (nerve I) (nerve J)).σ 0 (homEquiv' _ _ (nerveMap f))
    rw [← nerveHom_obj]
    exact SSet.σ_naturality_apply (nerveHom I J) 0 (nerveEquiv.symm f)
  apply twoCellEquiv.injective
  change HomotopyCategory.homMk (nerveEdge (𝟙 f)) = 𝟙 _
  rw [h, HomotopyCategory.homMk_id]

/-- The compositional 2-simplex in the functor category witnesses vertical composition. -/
theorem nerveCell_comp {f g h : I ⥤ J} (η : f ⟶ g) (θ : g ⟶ h) :
    nerveCell (η ≫ θ) = nerveCell η ≫ nerveCell θ := by
  obtain ⟨s⟩ := (nerve.nonempty_compStruct_iff η θ (η ≫ θ)).mpr rfl
  let t := s.map (nerveHom I J)
  apply twoCellEquiv.injective
  exact (HomotopyCategory.homMk_comp_homMk (e₀₁ := nerveEdge η) (e₁₂ := nerveEdge θ)
    (e₀₂ := nerveEdge (η ≫ θ)) (.mk t.simplex t.d₂ t.d₀ t.d₁)).symm

private theorem homMk_heq {S : SSet.{v}} {a b c d : S _⦋0⦌}
    {e : S.Edge a b} {e' : S.Edge c d} (h : e.edge = e'.edge) :
    HomotopyCategory.homMk e ≍ HomotopyCategory.homMk e' := by
  have h₁ := e.src_eq.symm.trans ((congrArg (S.δ 1) h).trans e'.src_eq)
  have h₂ := e.tgt_eq.symm.trans ((congrArg (S.δ 0) h).trans e'.tgt_eq)
  subst c d
  rw [Edge.ext h]

private theorem map_heq {A B : Type*} [Category* A] [Category* B]
    {F G : A ⥤ B} (h : F = G) {a b : A} (f : a ⟶ b) :
    F.map f ≍ G.map f := by subst G; rfl

private theorem nerveSpace (I J : Type v) [SmallCategory I] [SmallCategory J] :
    Quasicategory (sHom (nerve I) (nerve J)) :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory
    ⟨nerve I, inferInstance⟩ ⟨nerve J, inferInstance⟩

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition of a transformation gives left whiskering on the nerve. -/
theorem nerveCell_left (f : I ⥤ J) {g h : J ⥤ L} (η : g ⟶ h) :
    nerveCell (Functor.whiskerLeft f η) = ofHom (nerveMap f) ◁ nerveCell η := by
  let := nerveSpace J L
  apply twoCellEquiv.injective
  apply eq_of_heq
  refine HEq.trans ?_ (map_heq (precomp_comp_homFunctor (nerve L) (nerveMap f)) (nerveCell η)).symm
  change HomotopyCategory.homMk _ ≍
    (mapHomotopyCategory (eHomWhiskerRight SSet.{v} (nerveMap f) (nerve L))).map
      (HomotopyCategory.homMk (nerveEdge η))
  rw [mapHomotopyCategory_map_homMk]
  apply homMk_heq
  change (nerveHom I L).app (op ⦋1⦌) (ComposableArrows.mk₁ (((Functor.whiskeringLeft I J L).obj f).map η)) = _
  rw [← nerveMap_app_mk₁]
  apply Functor.functorHom_ext
  intro d α
  ext x
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition gives right whiskering, using preservation of composition in evaluation. -/
theorem nerveCell_right {f g : I ⥤ J} (η : f ⟶ g) (h : J ⥤ L) :
    nerveCell (Functor.whiskerRight η h) = nerveCell η ▷ ofHom (nerveMap h) := by
  let := nerveSpace I J
  apply twoCellEquiv.injective
  apply eq_of_heq
  refine HEq.trans ?_ (map_heq (postcomp_comp_homFunctor (nerve I) (nerveMap h)) (nerveCell η)).symm
  change HomotopyCategory.homMk _ ≍
    (mapHomotopyCategory ((eCoyoneda SSet.{v} (nerve I)).map (nerveMap h))).map
      (HomotopyCategory.homMk (nerveEdge η))
  rw [mapHomotopyCategory_map_homMk]
  apply homMk_heq
  change (nerveHom I L).app (op ⦋1⦌) (ComposableArrows.mk₁ (((Functor.whiskeringRight I J L).obj h).map η)) = _
  rw [← nerveMap_app_mk₁]
  apply Functor.functorHom_ext
  intro d α
  ext x
  refine Functor.hext ?_ ?_
  · intro; rfl
  intro i j u
  apply heq_of_eq
  exact (h.map_comp _ _).symm

open Bicategory.Opposite

private theorem op_eqToHom {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b}
    (h : f = g) : op2 (eqToHom h) = eqToHom (congrArg Quiver.Hom.op h) := by
  subst g
  rfl

/-- The 1-cell opposite is strict when the original bicategory is strict. -/
local instance strictOp (B : Type*) [Bicategory B] [Bicategory.Strict B] :
    Bicategory.Strict Bᵒᵖ where
  id_comp f := congrArg Quiver.Hom.op (Category.comp_id f.unop)
  comp_id f := congrArg Quiver.Hom.op (Category.id_comp f.unop)
  assoc f g h := congrArg Quiver.Hom.op (Category.assoc h.unop g.unop f.unop).symm
  leftUnitor_eqToIso f := by
    apply Iso.ext
    change op2 (Bicategory.rightUnitor f.unop).hom = _
    rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, op_eqToHom]
    rfl
  rightUnitor_eqToIso f := by
    apply Iso.ext
    change op2 (Bicategory.leftUnitor f.unop).hom = _
    rw [Bicategory.Strict.leftUnitor_eqToIso, eqToIso.hom, op_eqToHom]
    rfl
  associator_eqToIso f g h := by
    apply Iso.ext
    change op2 (Bicategory.associator h.unop g.unop f.unop).inv = _
    rw [Bicategory.Strict.associator_eqToIso, eqToIso.inv, op_eqToHom]
    rfl

private theorem op_conjugate {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {X Y : C} {a b c d : of X ⟶ of Y} (l : a = b) (r : c = d) (α : b ⟶ c) :
    opTwoCell (eqToHom l ≫ α ≫ eqToHom r) =
      eqToHom (congrArg opOneCell l) ≫ opTwoCell α ≫ eqToHom (congrArg opOneCell r) := by
  rw [opTwoCell_comp, opTwoCell_comp, opTwoCell_eqToHom, opTwoCell_eqToHom]

/-- Reverse 1-cells and retain 2-cells before applying the cotensor weight action. -/
def oppositeWeights {B : Type*} [Bicategory B] [Bicategory.Strict B]
    (F : StrictPseudofunctor B (HomotopyTwoCategory SSet.{v})) :
    StrictPseudofunctor Bᵒᵖ (HomotopyTwoCategory SSet.{v}ᵒᵖ) :=
  StrictPseudofunctor.mk'' {
    obj X := of (op (show SSet.{v} from F.obj X.unop))
    map f := opOneCell (F.map f.unop)
    map₂ η := opTwoCell (F.map₂ η.unop2)
    map₂_id f := by
      change opTwoCell (C := SSet.{v}) (F.map₂ (𝟙 f.unop)) = _
      rw [F.map₂_id]
      rfl
    map₂_comp η θ := by
      rw [unop2_comp, F.map₂_comp, opTwoCell_comp]
    map_id X := congrArg opOneCell (F.map_id X.unop)
    map_comp f g := congrArg opOneCell (F.map_comp g.unop f.unop)
    map₂_whisker_left := by
      intro A B D f g h η
      change opTwoCell (C := SSet.{v}) (F.map₂ (η.unop2 ▷ f.unop)) = _
      rw [F.map₂_whisker_right]
      simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
      erw [op_conjugate (C := SSet.{v}), opTwoCell_whiskerRight (C := SSet.{v})]
      rfl
    map₂_whisker_right := by
      intro A B D f g η h
      change opTwoCell (C := SSet.{v}) (F.map₂ (h.unop ◁ η.unop2)) = _
      rw [F.map₂_whisker_left]
      simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv]
      erw [op_conjugate (C := SSet.{v}), opTwoCell_whiskerLeft (C := SSet.{v})]
      rfl }

/-- The ordinary nerve as a quasicategory. -/
def nerveQCat (I : Type v) [SmallCategory I] : QCat.{v} := ⟨nerve I, inferInstance⟩

/-- The usual nerve map between the bundled quasicategories. -/
def nerveMapQCat (f : I ⥤ J) : nerveQCat I ⟶ nerveQCat J := ObjectProperty.homMk (nerveMap f)

/-- Regard a 2-cell between quasicategory maps as a 2-cell of simplicial weights. -/
def forgetCell {X Y : QCat.{v}} {f g : of X ⟶ of Y} (η : f ⟶ g) :
    ofHom f.hom ⟶ ofHom g.hom :=
  twoCellEquiv.symm (twoCellEquiv (C := QCat.{v}) (f := f) (g := g) η)

/-- Include the native homotopy 2-category of quasicategories into the simplicial weights. -/
def forgetQCat : StrictPseudofunctor (HomotopyTwoCategory QCat.{v}) (HomotopyTwoCategory SSet.{v}) :=
  StrictPseudofunctor.mk'' {
    obj X := of (show QCat.{v} from X).obj
    map f := ofHom (show (_ : QCat.{v}) ⟶ (_ : QCat.{v}) from f).hom
    map₂ η := forgetCell η
    map₂_id _ := rfl
    map₂_comp _ _ := rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by
      intro A B D f g h η
      apply eq_of_heq
      erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      rfl
    map₂_whisker_right := by
      intro A B D f g η h
      apply eq_of_heq
      erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      rfl }

/-- The 2-cell of quasicategories represented by the given transformation. -/
def nerveCellQCat {f g : I ⥤ J} (η : f ⟶ g) :
    ofHom (nerveMapQCat f) ⟶ ofHom (nerveMapQCat g) :=
  twoCellEquiv.symm (HomotopyCategory.homMk (nerveEdge η))

private theorem forget_injective {X Y : QCat.{v}} {f g : of X ⟶ of Y} :
    Function.Injective (forgetCell (f := f) (g := g)) := by
  intro α β h
  apply twoCellEquiv.injective
  exact congrArg (twoCellEquiv (C := SSet.{v}) (f := ofHom f.hom) (g := ofHom g.hom)) h

/-- The ordinary nerve acts on functors and natural transformations as a strict 2-functor. -/
def ordinaryNerve : StrictPseudofunctor Cat.{v, v} (HomotopyTwoCategory QCat.{v}) :=
  StrictPseudofunctor.mk'' {
    obj I := of (nerveQCat I)
    map f := ofHom (nerveMapQCat f.toFunctor)
    map₂ η := nerveCellQCat η.toNatTrans
    map₂_id f := by
      apply forget_injective
      exact nerveCell_id f.toFunctor
    map₂_comp η θ := by
      apply forget_injective
      exact nerveCell_comp η.toNatTrans θ.toNatTrans
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by
      intro A B D f g h η
      apply eq_of_heq
      erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      apply heq_of_eq
      apply forget_injective
      exact nerveCell_left f.toFunctor η.toNatTrans
    map₂_whisker_right := by
      intro A B D f g η h
      apply eq_of_heq
      erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
      apply heq_of_eq
      apply forget_injective
      exact nerveCell_right η.toNatTrans h.toFunctor }

open SimplicialCotensor DiagramLimits

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (A : C)

/-- Exercise 2.1.i(i). Restrict the cotensor action to quasicategory weights. -/
def qCatAction :
    StrictPseudofunctor (HomotopyTwoCategory QCat.{v})ᵒᵖ (HomotopyTwoCategory C) :=
  (oppositeWeights forgetQCat).comp (weightAction (fun U ↦ K.cotensor U A))

/-- Exercise 2.1.i(ii). Restrict once more along the nerve of small categories. -/
def catAction : StrictPseudofunctor Cat.{v, v}ᵒᵖ (HomotopyTwoCategory C) :=
  (oppositeWeights (ordinaryNerve.comp forgetQCat)).comp (weightAction (fun U ↦ K.cotensor U A))

/-- On quasicategory maps the action is the original cotensor restriction. -/
theorem qCatAction_map {P Q : QCat.{v}} (f : P ⟶ Q) :
    (qCatAction K A).map (ofHom f).op = restriction K A f.hom :=
  weightAction_map_diagramRestriction K f.hom

/-- On ordinary functors the action is restriction along the nerve map. -/
theorem catAction_map (f : I ⥤ J) :
    (catAction K A).map f.toCatHom.op = restriction K A (nerveMap f) :=
  weightAction_map_diagramRestriction K (nerveMap f)

/-- The action on transformations agrees with the quasicategory action on their nerve edges. -/
theorem catAction_map₂ {f g : I ⥤ J} (η : f ⟶ g) :
    (catAction K A).map₂ (op2 η.toCatHom₂) =
      (qCatAction K A).map₂ (op2 (nerveCellQCat η)) := rfl

/-- Exercise 2.1.i(iii). Restriction along the right adjoint is left adjoint to restriction along the left adjoint. -/
def inducedAdjunction {f : I ⥤ J} {g : J ⥤ I} (a : CategoryTheory.Adjunction f g) :
    Bicategory.Adjunction (restriction K A (nerveMap g)) (restriction K A (nerveMap f)) :=
  restrictionAdjunction K A ((ordinaryNerve.comp forgetQCat).mapAdjunction a.toCat)

end

end LeanFormalizations.InfinityCosmos.NerveRestriction
