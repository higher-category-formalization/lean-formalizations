module

public import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.QuasicategoryReplacement
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Testing categorical equivalences on ordinary homotopy categories

The test of [HTT Proposition 2.2.5.8](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L1470-L1485)
by equivalences of ordinary categories agrees with the isomorphism-class
criterion used here. Comparison with the coherent-realization definition is
a separate step. We also give the postcomposition test on the native simplicial
representables of quasicategories, as used in the proof of
[Riehl–Verity Theorem 1.4.7](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=50).
-/

public section

open CategoryTheory MonoidalClosed MorphismProperty Opposite SimplicialCategory

universe v u

/-- An equivalence of ordinary categories acts bijectively on isomorphism classes. -/
theorem CategoryTheory.isomorphismClasses.bijective_map_of_isEquivalence
    {C D : Cat.{v, u}} (F : C ⟶ D) [F.toFunctor.IsEquivalence] :
    Function.Bijective (isomorphismClasses.map F) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro X Y h
    obtain ⟨e⟩ : Nonempty (F.toFunctor.obj X ≅ F.toFunctor.obj Y) := Quotient.exact h
    exact _root_.Quotient.sound ⟨F.toFunctor.preimageIso e⟩
  · intro y
    refine Quotient.inductionOn y ?_
    intro Y
    exact ⟨_root_.Quotient.mk _ (F.toFunctor.objPreimage Y),
      _root_.Quotient.sound ⟨F.toFunctor.objObjPreimageIso Y⟩⟩

namespace SSet

/-- Joyal's weak categorical equivalence test. The endpoints are arbitrary
simplicial sets. The ordinary functors are induced by restriction along the given map. -/
theorem categoricalEquivalences_iff_isEquivalence_hoFunctor_pre {A B : SSet.{u}} (f : A ⟶ B) :
    categoricalEquivalences f ↔ ∀ (Q : SSet.{u}) [Q.Quasicategory],
      (hoFunctor.map ((pre f).app Q)).toFunctor.IsEquivalence := by
  constructor
  · intro hf Q _
    exact isEquivalence_hoFunctor_map_of_categoricalEquivalences
      ((categoricalEquivalences_iff_pre f).mp hf Q)
  · intro h Q _
    let := h Q
    exact isomorphismClasses.bijective_map_of_isEquivalence (hoFunctor.map ((pre f).app Q))

/-- Between quasicategories one may instead test postcomposition on the
homotopy category of each functor space, with arbitrary simplicial source. -/
theorem categoricalEquivalences_iff_isEquivalence_hoFunctor_ihom
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) :
    categoricalEquivalences f ↔ ∀ K : SSet.{u},
      (hoFunctor.map ((ihom K).map f)).toFunctor.IsEquivalence := by
  constructor
  · intro hf K
    exact isEquivalence_hoFunctor_map_of_categoricalEquivalences (hf.ihom_map K)
  · intro h
    apply (categoricalEquivalences_iff_postcomposition f).mpr
    intro K
    let := h K
    exact isomorphismClasses.bijective_map_of_isEquivalence (hoFunctor.map ((ihom K).map f))

/-- On the quasicategory model, equivalences are precisely the maps whose
native representables induce equivalences of ordinary homotopy categories. -/
theorem QCat.categoricalEquivalences_iff_hoRepresentable {A B : QCat.{u}} (f : A ⟶ B) :
    categoricalEquivalences ((ObjectProperty.ι Quasicategory).map f) ↔
      ∀ X : QCat.{u},
        (hoFunctor.map (((sHomFunctor (C := QCat.{u})).obj (op X)).map f)).toFunctor.IsEquivalence := by
  let ι : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
  let : Quasicategory (ι.obj A) := A.property
  let : Quasicategory (ι.obj B) := B.property
  constructor
  · intro hf X
    have h (Y : QCat.{u}) :
        Quasicategory (((sHomFunctor (C := QCat.{u})).obj (op X)).obj Y) := by
      let : Quasicategory Y.obj := Y.property
      exact inferInstanceAs (Quasicategory ((ihom X.obj).obj Y.obj))
    let := h A
    let := h B
    exact isEquivalence_hoFunctor_map_of_categoricalEquivalences
      ((QCat.categoricalEquivalences_iff_representable f).mp hf X)
  · intro h
    apply (categoricalEquivalences_iff_postcomposition (ι.map f)).mpr
    intro K
    let T := hoFunctor ⋙ isomorphismClasses
    let X : QCat.{u} := ⟨quasicategoryReplacement.obj K, inferInstance⟩
    -- Transfer the native test to the ambient internal hom at the replacement of K.
    have post : IsIso (T.map ((ihom X.obj).map (ι.map f))) := by
      let := h X
      apply ((isomorphisms (Type u)).inverseImage T).arrow_mk_iso_iff
        (Arrow.isoMk ((QCat.sHomFunctorIso X).app A) ((QCat.sHomFunctorIso X).app B)
          ((QCat.sHomFunctorIso X).hom.naturality f).symm) |>.mp
      exact (CategoryTheory.isIso_iff_bijective _).mpr
        (isomorphismClasses.bijective_map_of_isEquivalence
          (hoFunctor.map (((sHomFunctor (C := QCat.{u})).obj (op X)).map f)))
    -- The inner-anodyne unit induces a bijection on classes into both endpoints.
    let i : K ⟶ X.obj := quasicategoryReplacementUnit.app K
    have unit (Y : SSet.{u}) [Y.Quasicategory] : IsIso (T.map ((pre i).app Y)) :=
      (CategoryTheory.isIso_iff_bijective _).mpr
        ((innerAnodyneExtensions_quasicategoryReplacementUnit K).categoricalEquivalence Y)
    rw [← CategoryTheory.isIso_iff_bijective, ← isIso_comp_left_iff (T.map ((pre i).app (ι.obj A))),
      ← T.map_comp, ← (pre i).naturality, T.map_comp]
    infer_instance

end SSet
