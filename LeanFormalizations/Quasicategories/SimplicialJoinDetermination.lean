module

public import LeanFormalizations.Quasicategories.SimplicialJoinAugmentedStandards
public import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.Limits.IsConnected
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Determination of the simplicial join

HTT Remark 1.2.8.2 (IAS April 9, 2017, printed p. 40). A comparison
with ordinal sum on the standard simplices extends uniquely to an
isomorphism with the join if each fixed-factor functor preserves colimits
under that factor.

The canonical diagram of ordinary simplices need not be connected.
Include the empty simplex. It gives an initial object in every such
diagram, without changing its colimit. This lets us work with the
underlying functors, since forgetting the structure map out of the
fixed factor preserves connected colimits.
-/

public section

open CategoryTheory Limits CategoryTheory.Functor
open scoped CategoryTheory.Prod

universe u v w

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Adding the empty simplex preserves the canonical colimit presentation
of every simplicial set. -/
theorem stdSimplexWithEmpty_isDense : stdSimplexWithEmpty.{u}.IsDense where
  isDenseAt X := by
    let I : CostructuredArrow SSet.stdSimplex X ⥤ CostructuredArrow stdSimplexWithEmpty X :=
      CostructuredArrow.pre WithInitial.incl stdSimplexWithEmpty X
    let h : SSet.stdSimplex.{u}.DenseAt X := denseAtUliftYoneda X
    refine ⟨{ desc := fun s ↦ h.desc (s.whisker I)
              fac := ?_
              uniq := fun s m w ↦ h.uniq (s.whisker I) m (fun j ↦ w (I.obj j)) }⟩
    intro s j
    obtain ⟨a, f, rfl⟩ := CostructuredArrow.mk_surjective j
    cases a with
    | star => exact initialIsInitial.hom_ext _ _
    | of p => exact h.fac (s.whisker I) (CostructuredArrow.mk (Y := p) f)

/-- The unique empty simplex is initial, even for an empty or
disconnected simplicial set. -/
theorem isConnected_augmentedSimplexDiagram (X : SSet.{u}) :
    IsConnected (CostructuredArrow stdSimplexWithEmpty X) := by
  let e : CostructuredArrow stdSimplexWithEmpty X :=
    CostructuredArrow.mk (S := stdSimplexWithEmpty.{u}) (Y := WithInitial.star) (initial.to X)
  have h : IsInitial e :=
    IsInitial.ofUniqueHom (fun j ↦ CostructuredArrow.homMk
      (WithInitial.starInitial.to j.left) (initialIsInitial.hom_ext _ _))
      (fun _ f ↦ CostructuredArrow.hom_ext _ _ (WithInitial.starInitial.hom_ext _ _))
  exact isConnected_of_isInitial _ h

section

variable {C : Type v} [Category.{w} C]

/-- Restriction to the augmented simplices is bijective on transformations
out of a functor preserving the connected canonical presentations. -/
theorem stdSimplexWithEmpty_restriction_bijective (F G : SSet.{u} ⥤ C)
    (hF : ∀ X : SSet.{u}, PreservesColimitsOfShape (CostructuredArrow stdSimplexWithEmpty X) F) :
    Function.Bijective (fun α : F ⟶ G ↦ whiskerLeft stdSimplexWithEmpty α) := by
  let D := stdSimplexWithEmpty.{u}
  let : D.IsDense := stdSimplexWithEmpty_isDense
  let : F.PreservesPointwiseLeftKanExtension D D := fun X ↦ by
    let := hF X
    infer_instance
  let η : D ⋙ F ⟶ D ⋙ (𝟭 _ ⋙ F) :=
    whiskerRight D.rightUnitor.inv F ≫ (D.associator _ _).hom
  let : (𝟭 _ ⋙ F).IsLeftKanExtension η :=
    PreservesLeftKanExtension.preserves (𝟭 _) D.rightUnitor.inv
  let : F.IsLeftKanExtension (𝟙 (D ⋙ F)) :=
    isLeftKanExtension_of_iso (leftUnitor F) η _ (by ext; simp [η])
  have h := (F.homEquivOfIsLeftKanExtension (𝟙 (D ⋙ F)) G).bijective
  simpa only [homEquivOfIsLeftKanExtension, Equiv.coe_fn_mk, Category.id_comp] using h

-- Write a transformation on pairs of augmented ordinals in the order
-- obtained by restricting the first variable, flipping, then restricting
-- the second variable.
private def restrictedComponents {F G : SSet.{u} × SSet.{u} ⥤ C}
    (β : stdSimplexWithEmpty.prod stdSimplexWithEmpty ⋙ F ⟶
      stdSimplexWithEmpty.prod stdSimplexWithEmpty ⋙ G) :
    stdSimplexWithEmpty ⋙ (stdSimplexWithEmpty ⋙ curry.obj F).flip ⟶
      stdSimplexWithEmpty ⋙ (stdSimplexWithEmpty ⋙ curry.obj G).flip where
  app b :=
    { app := fun a ↦ β.app (a, b)
      naturality := fun a a' f ↦ by
        have h := β.naturality (f ×ₘ 𝟙 b)
        simp only [CategoryTheory.Functor.comp_map, prod_map, CategoryTheory.Functor.map_id] at h
        exact h }
  naturality := fun b b' g ↦ by
    apply NatTrans.ext
    funext a
    have h := β.naturality (𝟙 a ×ₘ g)
    simp only [CategoryTheory.Functor.comp_map, prod_map, CategoryTheory.Functor.map_id] at h
    exact h

/-- A transformation out of a bifunctor preserving the canonical
presentations in each variable is uniquely specified on pairs of
augmented standard simplices. The target functor is unrestricted. -/
theorem stdSimplexWithEmpty_prod_restriction_bijective (F G : SSet.{u} × SSet.{u} ⥤ C)
    (hl : ∀ K X : SSet.{u}, PreservesColimitsOfShape (CostructuredArrow stdSimplexWithEmpty X)
      ((curry.obj F).obj K))
    (hr : ∀ K X : SSet.{u}, PreservesColimitsOfShape (CostructuredArrow stdSimplexWithEmpty X)
      ((curry.obj F).flip.obj K)) :
    Function.Bijective (fun α : F ⟶ G ↦
      whiskerLeft (stdSimplexWithEmpty.prod stdSimplexWithEmpty) α) := by
  have h₁ := stdSimplexWithEmpty_restriction_bijective (curry.obj F) (curry.obj G)
    (fun X ↦ preservesColimitsOfShape_of_evaluation _ _ (fun K ↦ hr K X))
  have h₂ := stdSimplexWithEmpty_restriction_bijective
    (stdSimplexWithEmpty ⋙ curry.obj F).flip (stdSimplexWithEmpty ⋙ curry.obj G).flip
    (fun X ↦ preservesColimitsOfShape_of_evaluation _ _
      (fun a ↦ hl (stdSimplexWithEmpty.{u}.obj a) X))
  let P := stdSimplexWithEmpty.{u}.prod stdSimplexWithEmpty
  have h : Function.Bijective (fun α : F ⟶ G ↦ restrictedComponents (whiskerLeft P α)) :=
    h₂.comp ((flipping.fullyFaithfulFunctor.map_bijective _ _).comp
      (h₁.comp (fullyFaithfulCurry.map_bijective F G)))
  constructor
  · exact fun _ _ e ↦ h.1 (congrArg restrictedComponents e)
  · intro β
    obtain ⟨α, ha⟩ := h.2 (restrictedComponents β)
    refine ⟨α, ?_⟩
    apply NatTrans.ext
    funext ⟨a, b⟩
    exact NatTrans.congr_app (NatTrans.congr_app ha b) a

end

private theorem preserves_augmentedSimplexDiagram_of_under {F : SSet.{u} ⥤ SSet.{u}}
    {K : SSet.{u}} (h : ∃ L : SSet.{u} ⥤ Under K, PreservesColimitsOfSize.{0, u} L ∧
      Nonempty (L ⋙ Under.forget K ≅ F)) (X : SSet.{u}) :
    PreservesColimitsOfShape (CostructuredArrow stdSimplexWithEmpty X) F := by
  obtain ⟨L, hL, ⟨e⟩⟩ := h
  let := isConnected_augmentedSimplexDiagram X
  exact preservesColimitsOfShape_of_natIso e

/-- HTT Remark 1.2.8.2. A comparison with ordinal sum on all augmented
standards extends uniquely to the join. It suffices that the fixed-factor
functors of `M` lift to colimit-preserving functors into the undercategories.
Index categories with objects in universe `u` and morphisms in universe
zero suffice. -/
theorem simplicialJoin_unique_of_under_colimits (M : SSet.{u} × SSet.{u} ⥤ SSet.{u})
    (hl : ∀ K : SSet.{u}, ∃ L : SSet.{u} ⥤ Under K, PreservesColimitsOfSize.{0, u} L ∧
      Nonempty (L ⋙ Under.forget K ≅ (curry.obj M).obj K))
    (hr : ∀ K : SSet.{u}, ∃ R : SSet.{u} ⥤ Under K, PreservesColimitsOfSize.{0, u} R ∧
      Nonempty (R ⋙ Under.forget K ≅ (curry.obj M).flip.obj K))
    (φ : stdSimplexWithEmpty.prod stdSimplexWithEmpty ⋙ M ≅
      MonoidalCategory.tensor AugmentedSimplexCategory ⋙ stdSimplexWithEmpty) :
    ∃! e : M ≅ simplicialJoinBifunctor,
      isoWhiskerLeft (stdSimplexWithEmpty.prod stdSimplexWithEmpty) e =
        φ ≪≫ simplicialJoinAugmentedStdNatIso.symm := by
  let P := stdSimplexWithEmpty.{u}.prod stdSimplexWithEmpty
  let J := simplicialJoinBifunctor.{u}
  let χ : P ⋙ M ≅ P ⋙ J := φ ≪≫ simplicialJoinAugmentedStdNatIso.symm
  have hM (G : SSet.{u} × SSet.{u} ⥤ SSet.{u}) :
      Function.Bijective (fun α : M ⟶ G ↦ whiskerLeft P α) :=
    stdSimplexWithEmpty_prod_restriction_bijective M G
      (fun K ↦ preserves_augmentedSimplexDiagram_of_under (hl K))
      (fun K ↦ preserves_augmentedSimplexDiagram_of_under (hr K))
  have hJ (G : SSet.{u} × SSet.{u} ⥤ SSet.{u}) :
      Function.Bijective (fun α : J ⟶ G ↦ whiskerLeft P α) := by
    apply stdSimplexWithEmpty_prod_restriction_bijective
    · intro K X
      let := isConnected_augmentedSimplexDiagram X
      exact simplicialJoinLeft_preservesConnectedColimits _ K
    · intro K X
      let := isConnected_augmentedSimplexDiagram X
      exact simplicialJoinRight_preservesConnectedColimits _ K
  obtain ⟨f, hf : whiskerLeft P f = χ.hom⟩ := (hM J).2 χ.hom
  obtain ⟨g, hg : whiskerLeft P g = χ.inv⟩ := (hJ M).2 χ.inv
  refine ⟨⟨f, g, ?_, ?_⟩, Iso.ext hf, ?_⟩
  · apply (hM M).1
    change whiskerLeft P (f ≫ g) = 𝟙 _
    rw [whiskerLeft_comp, hf, hg, χ.hom_inv_id]
  · apply (hJ J).1
    change whiskerLeft P (g ≫ f) = 𝟙 _
    rw [whiskerLeft_comp, hg, hf, χ.inv_hom_id]
  · intro e he
    exact Iso.ext ((hM J).1 ((congrArg Iso.hom he).trans hf.symm))

-- The actual join meets both lift hypotheses using the undercategories
-- of all simplicial sets, including the empty one.
example :
    ∃! e : simplicialJoinBifunctor.{u} ≅ simplicialJoinBifunctor,
      isoWhiskerLeft (stdSimplexWithEmpty.prod stdSimplexWithEmpty) e = Iso.refl _ := by
  have h := simplicialJoin_unique_of_under_colimits simplicialJoinBifunctor.{u}
    (fun K ↦ ⟨simplicialJoinUnderLeft K,
      ⟨fun {J} _ ↦ simplicialJoinUnderLeft_preservesColimitsOfShape K J⟩, ⟨Iso.refl _⟩⟩)
    (fun K ↦ ⟨simplicialJoinUnderRight K,
      ⟨fun {J} _ ↦ simplicialJoinUnderRight_preservesColimitsOfShape K J⟩, ⟨Iso.refl _⟩⟩)
    simplicialJoinAugmentedStdNatIso
  simpa using h

end

end LeanFormalizations.Quasicategories
