module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
public import LeanFormalizations.InfinityCosmos.QuasicategoryExponentials
public import LeanFormalizations.Quasicategories.KanGeneratorSquare
import all LeanFormalizations.InfinityCosmos.QuasicategoryExponentials

/-!
# Products of functor spaces and joint adjunction families

[Riehl–Verity, Elements, Exercise 1.2.ii][ex], including the enriched
comparison [(1.2.8)][cmp]. We use the chosen quasicategory product and
its projections. The Yoneda argument works in all simplicial sets, so
the parameter of a family need not itself be a quasicategory.

Apply the comparison to the joint locus of Hub #4283. This checks common
eligibility in the homotopy 2-category, before any coherent extension.

Uses Mathlib's [cartesian comparisons][cart] (Morrison, Hudon, Topaz,
Carlier), [currying][closed] (Morrison, Mehta, Carranza, Riou),
[Yoneda criterion][yon] (Morrison), [ordinary enrichment][enr] (Riou)
and [pullback pasting][pb] (Morrison, Riou, Sönne).

[ex]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=41
[cmp]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=31
[cart]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L570-L732
[closed]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L146-L204
[yon]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean#L891-L899
[enr]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean
[pb]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L76-L198
-/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed SimplicialCategory SSet
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd)

open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos

noncomputable section

namespace FamilyProducts

variable (X A B : SSet.{v})

local notation "pc" => CartesianMonoidalCategory.prodComparison

/-- The two uncurried projections determine and realize every parameterized pair. -/
theorem compare_bijective (T : SSet.{v}) :
    Function.Bijective (fun f : T ⟶ (ihom X).obj (A ⊗ B) ↦ f ≫ pc (ihom X) A B) := by
  constructor
  · intro f g h
    apply uncurry_injective
    apply CartesianMonoidalCategory.hom_ext
    · rw [← uncurry_natural_right, ← uncurry_natural_right,
        ← CartesianMonoidalCategory.prodComparison_fst, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun p ↦ uncurry (p ≫ fst _ _)) h
    · rw [← uncurry_natural_right, ← uncurry_natural_right,
        ← CartesianMonoidalCategory.prodComparison_snd, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun p ↦ uncurry (p ≫ snd _ _)) h
  · intro p
    refine ⟨curry (lift (uncurry (p ≫ fst _ _)) (uncurry (p ≫ snd _ _))), ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, lift_fst]
    · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, lift_snd]

/-- Yoneda detects the isomorphism without any fibrancy condition on X. -/
theorem powerProduct_isIso : IsIso (pc (ihom X) A B) :=
  isIso_of_yoneda_map_bijective _ (compare_bijective X A B)

section QCat

open SimplicialExponential

variable (X A B : QCat.{v})

/-- The chosen product has its ordinary universal property. -/
theorem pairing (f : X ⟶ A) (g : X ⟶ B) :
    ∃! p : X ⟶ A ⨯ B, p ≫ prod.fst = f ∧ p ≫ prod.snd = g :=
  ⟨prod.lift f g, ⟨prod.lift_fst _ _, prod.lift_snd _ _⟩,
    fun _ hp ↦ prod.hom_ext (hp.1.trans (prod.lift_fst f g).symm)
      (hp.2.trans (prod.lift_snd f g).symm)⟩

/-- The Yoneda comparison for the chosen quasicategory product. -/
def homProductIso :
    sHom X (A ⨯ B) ≅ sHom X A ⊗ sHom X B := by
  let : IsIso (pc (ihom X.obj) A.obj B.obj) := powerProduct_isIso X.obj A.obj B.obj
  change (ihom X.obj).obj (A ⨯ B).obj ≅
    (ihom X.obj).obj A.obj ⊗ (ihom X.obj).obj B.obj
  exact (ihom X.obj).mapIso (quasicategoryProductIso A B) ≪≫
    asIso (pc (ihom X.obj) A.obj B.obj)

/-- This is precisely the comparison (1.2.8) induced by the projections
in the simplicial enrichment. -/
theorem conical :
    (homProductIso X A B).hom =
      lift (eHomWhiskerLeft SSet.{v} X (prod.fst : A ⨯ B ⟶ A))
        (eHomWhiskerLeft SSet.{v} X (prod.snd : A ⨯ B ⟶ B)) := by
  rw [nativeWhiskerLeft, nativeWhiskerLeft]
  change (ihom X.obj).map (quasicategoryProductIso A B).hom ≫
    pc (ihom X.obj) A.obj B.obj =
    lift ((ihom X.obj).map (prod.fst : A ⨯ B ⟶ A).hom)
      ((ihom X.obj).map (prod.snd : A ⨯ B ⟶ B).hom)
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, ← Functor.map_comp,
      quasicategoryProductIso_hom_fst, lift_fst]
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, ← Functor.map_comp,
      quasicategoryProductIso_hom_snd, lift_snd]

/-- Bundle the comparison as an isomorphism between the chosen
exponential quasicategory and the chosen product of exponentials. -/
def exponentialIso : (quasicategory X (A ⨯ B)).obj ≅
    (quasicategory X A).obj ⨯ (quasicategory X B).obj :=
  ObjectProperty.isoMk _ ((homProductIso X A B) ≪≫
    (quasicategoryProductIso (quasicategory X A).obj (quasicategory X B).obj).symm)

private theorem vertex_post {Y Z : QCat.{v}} (f : X ⟶ Y) (p : Y ⟶ Z) :
    (eHomWhiskerLeft SSet.{v} X p).app _ (homEquiv' X Y f) = homEquiv' X Z (f ≫ p) := by
  have h : eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} X p = eHomEquiv SSet.{v} (f ≫ p) := by
    rw [eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]
  exact congrArg (fun k ↦ k.app _ PUnit.unit) h

/-- Degree zero of the enriched comparison gives precisely the two
ordinary projections, for every map into the product. -/
theorem vertices (p : X ⟶ A ⨯ B) :
    (homProductIso X A B).hom.app _ (homEquiv' X _ p) =
      (homEquiv' X A (p ≫ prod.fst), homEquiv' X B (p ≫ prod.snd)) := by
  rw [conical]
  exact Prod.ext (vertex_post X p prod.fst) (vertex_post X p prod.snd)

/-- The inverse at degree zero computes ordinary pairing. -/
theorem vertices_inv (f : X ⟶ A) (g : X ⟶ B) :
    (homProductIso X A B).inv.app _ (homEquiv' X A f, homEquiv' X B g) =
      homEquiv' X _ (prod.lift f g) := by
  have h := vertices X A B (prod.lift f g)
  have w := h.trans (congrArg₂ Prod.mk (congrArg (homEquiv' X A) (prod.lift_fst f g))
    (congrArg (homEquiv' X B) (prod.lift_snd f g)))
  rw [← w]
  exact congrArg (fun k ↦ k.app _ (homEquiv' X _ (prod.lift f g))) (homProductIso X A B).hom_inv_id

end QCat


open HomotopyTwoCategory Quasicategories

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {X Y : C} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "V" => (eligibleCounitRepresentatives f g : SSet)

local notation "J" => jointAdjunctionRepresentatives f g

/-- Retain the two families of representatives separately. -/
def splitPair (P : SSet.{v}) : (ihom P).obj (J : SSet.{v}) ⟶
    (ihom P).obj U ⊗ (ihom P).obj V :=
  (ihom P).map (J).ι ≫ pc (ihom P) U V

/-- A pair of families lifts uniquely exactly when each vertex pair
comes from one adjunction. No global choice of that adjunction is required. -/
theorem joint_iff {P T : SSet.{v}} (a : T ⟶ (ihom P).obj U) (b : T ⟶ (ihom P).obj V) :
    (∃! t : T ⟶ (ihom P).obj (J : SSet.{v}), t ≫ splitPair f g P = lift a b) ↔
      ∀ v : (P ⊗ T) _⦋0⦌, ∃ d : Bicategory.Adjunction f g,
        d.unit = (eligibleUnitComponentsEquiv f g (π₀.mk ((uncurry a).app _ v))).val ∧
        d.counit = (eligibleCounitComponentsEquiv f g (π₀.mk ((uncurry b).app _ v))).val := by
  have fac := factors_jointAdjunctionRepresentatives_iff f g (lift (uncurry a) (uncurry b))
  simp only [lift_fst, lift_snd] at fac
  rw [← fac]
  have eqn (t : T ⟶ (ihom P).obj (J : SSet.{v})) :
      t ≫ splitPair f g P = lift a b ↔ uncurry t ≫ (J).ι = lift (uncurry a) (uncurry b) := by
    have h : curry (lift (uncurry a) (uncurry b)) ≫ pc (ihom P) U V = lift a b := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, lift_fst]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, lift_fst]
      · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, lift_snd]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, lift_snd]
    let : IsIso (pc (ihom P) U V) := powerProduct_isIso P U V
    rw [splitPair, ← Category.assoc, ← h, cancel_mono, ← uncurry_natural_right,
      ← uncurry_injective.eq_iff, uncurry_curry]
  constructor
  · rintro ⟨t, ht, -⟩
    exact ⟨uncurry t, (eqn t).mp ht⟩
  · rintro ⟨u, hu⟩
    refine ⟨curry u, (eqn _).mpr (by rw [uncurry_curry, hu]), fun t ht ↦ ?_⟩
    apply uncurry_injective
    rw [uncurry_curry, ← cancel_mono (J).ι, hu]
    exact (eqn t).mp ht

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "Ff" => CategoryTheory.Functor.obj (mapHom F X Y) f
local notation "Fg" => CategoryTheory.Functor.obj (mapHom F Y X) g
local notation "k" => eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY
local notation "l" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY
local notation "J'" => jointAdjunctionRepresentatives Ff Fg

local notation "res" => jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY

/-- The comparison detects joint families by strict pullback along
the actual pair of powered comparisons, and is a homotopy equivalence. -/
theorem joint_comparison (P : SSet.{v}) :
    IsPullback (splitPair f g P) ((ihom P).map res)
      ((ihom P).map k ⊗ₘ (ihom P).map l) (splitPair Ff Fg P) ∧
    HasSimplicialHomotopyInverse ((ihom P).map res) := by
  refine ⟨?_, KanGeneratorSquare.power_homotopyInverse P
    (hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY)⟩
  let : IsIso (pc (ihom P) U V) := powerProduct_isIso P U V
  let : IsIso (pc (ihom P) (eligibleUnitRepresentatives Ff Fg : SSet)
      (eligibleCounitRepresentatives Ff Fg : SSet)) := powerProduct_isIso P _ _
  refine ((isPullback_jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY).map
    (ihom P)).paste_horiz ?_
  exact IsPullback.of_horiz_isIso ⟨(CartesianMonoidalCategory.prodComparison_natural
    (ihom P) k l).symm⟩

end FamilyProducts

end

end LeanFormalizations.InfinityCosmos
