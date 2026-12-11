module

public import LeanFormalizations.InfinityCosmos.Cotensor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Induced maps of simplicial cotensors

The actual evaluation and its simplicial universal property determine
restriction in the weight and postcomposition in the target. Their mixed
square induces the Leibniz map needed in Riehl–Verity's ∞-cosmos axioms
(*Elements of ∞-Category Theory*, Definition 1.2.1 and Appendix A.4).
-/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.SimplicialCotensor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {K L : SSet.{v}} {A B X : C}

/-- Ordinary maps into a simplicial cotensor correspond to parameterized families. -/
noncomputable def homEquiv (T : SimplicialCotensor K A) (X : C) :
    (X ⟶ T.obj) ≃ (K ⟶ sHom X A) :=
  (eHomEquiv SSet.{v}).trans (((Iso.refl _).homCongr (T.homIso X)).trans
    curryHomEquiv'.symm)

set_option backward.isDefEq.respectTransparency false in
/-- The family represented by a map is obtained by precomposing the evaluation. -/
theorem homEquiv_apply (T : SimplicialCotensor K A) (f : X ⟶ T.obj) :
    T.homEquiv X f = T.eval ≫ eHomWhiskerRight SSet.{v} f A := by
  change uncurry' ((𝟙 _) ≫ eHomEquiv SSet.{v} f ≫ cotensorComparison T.eval X) = _
  rw [Category.id_comp, uncurry', uncurry_natural_left, cotensorComparison, uncurry_curry]
  simp only [Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
    braiding_tensorUnit_right, whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc, eHomWhiskerRight, sHomComp]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- Restrict a cotensor along a map of simplicial weights. -/
noncomputable def restrict (T : SimplicialCotensor L A) (U : SimplicialCotensor K A) (i : K ⟶ L) :
    T.obj ⟶ U.obj :=
  (U.homEquiv T.obj).symm (i ≫ T.eval)

/-- Postcompose a cotensor along a map of the objects being cotensored. -/
noncomputable def postcompose (T : SimplicialCotensor K A) (U : SimplicialCotensor K B) (f : A ⟶ B) :
    T.obj ⟶ U.obj :=
  (U.homEquiv T.obj).symm (T.eval ≫ eHomWhiskerLeft SSet.{v} T.obj f)

/-- Evaluation of the restriction is the original family restricted to the smaller weight. -/
@[reassoc]
theorem eval_restrict (T : SimplicialCotensor L A) (U : SimplicialCotensor K A) (i : K ⟶ L) :
    U.eval ≫ eHomWhiskerRight SSet.{v} (T.restrict U i) A = i ≫ T.eval := by
  rw [← homEquiv_apply]
  exact Equiv.apply_symm_apply _ _

/-- Evaluation of postcomposition is the postcomposed family. -/
@[reassoc]
theorem eval_postcompose (T : SimplicialCotensor K A) (U : SimplicialCotensor K B) (f : A ⟶ B) :
    U.eval ≫ eHomWhiskerRight SSet.{v} (T.postcompose U f) B =
      T.eval ≫ eHomWhiskerLeft SSet.{v} T.obj f := by
  rw [← homEquiv_apply]
  exact Equiv.apply_symm_apply _ _

/-- Restriction of the weight commutes with postcomposition of the target. -/
theorem restrict_postcompose
    (S : SimplicialCotensor L A) (T : SimplicialCotensor K A)
    (U : SimplicialCotensor L B) (V : SimplicialCotensor K B)
    (i : K ⟶ L) (f : A ⟶ B) :
    S.restrict T i ≫ T.postcompose V f = S.postcompose U f ≫ U.restrict V i := by
  apply (V.homEquiv S.obj).injective
  rw [homEquiv_apply, homEquiv_apply, eHomWhiskerRight_comp, eHomWhiskerRight_comp,
    eval_postcompose_assoc, eval_restrict_assoc, eHom_whisker_exchange,
    eval_restrict_assoc, eval_postcompose]

/-- Restriction along an identity weight acts as the identity. -/
theorem restrict_id (T : SimplicialCotensor K A) :
    T.restrict T (𝟙 K) = 𝟙 T.obj := by
  apply (T.homEquiv T.obj).injective
  simp [homEquiv_apply, eval_restrict]

/-- Restriction is contravariantly functorial in the weight. -/
theorem restrict_comp {M : SSet.{v}} (T : SimplicialCotensor K A)
    (U : SimplicialCotensor L A) (W : SimplicialCotensor M A) (i : K ⟶ L) (j : L ⟶ M) :
    W.restrict T (i ≫ j) = W.restrict U j ≫ U.restrict T i := by
  apply (T.homEquiv W.obj).injective
  simp only [homEquiv_apply, eHomWhiskerRight_comp, eval_restrict_assoc, eval_restrict, Category.assoc]

/-- Postcomposition by the identity acts as the identity. -/
theorem postcompose_id (T : SimplicialCotensor K A) :
    T.postcompose T (𝟙 A) = 𝟙 T.obj := by
  apply (T.homEquiv T.obj).injective
  simp [homEquiv_apply, eval_postcompose]

/-- Postcomposition is covariantly functorial in the object. -/
theorem postcompose_comp {D : C} (T : SimplicialCotensor K A)
    (U : SimplicialCotensor K B) (W : SimplicialCotensor K D) (f : A ⟶ B) (g : B ⟶ D) :
    T.postcompose W (f ≫ g) = T.postcompose U f ≫ U.postcompose W g := by
  apply (W.homEquiv T.obj).injective
  simp only [homEquiv_apply, eHomWhiskerRight_comp, eHomWhiskerLeft_comp, eval_postcompose_assoc,
    eval_postcompose]
  rw [eHom_whisker_exchange, eval_postcompose_assoc]

/-- The two universal cotensor maps induce the Leibniz map into their pullback. -/
noncomputable def leibnizMap
    (S : SimplicialCotensor L A) (T : SimplicialCotensor K A)
    (U : SimplicialCotensor L B) (V : SimplicialCotensor K B)
    (i : K ⟶ L) (f : A ⟶ B)
    [HasPullback (T.postcompose V f) (U.restrict V i)] :
    S.obj ⟶ pullback (T.postcompose V f) (U.restrict V i) :=
  pullback.lift (S.restrict T i) (S.postcompose U f) (restrict_postcompose S T U V i f)

end LeanFormalizations.InfinityCosmos.SimplicialCotensor
