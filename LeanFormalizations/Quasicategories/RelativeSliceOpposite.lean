module

public import LeanFormalizations.Quasicategories.FibrationDuality
public import LeanFormalizations.Quasicategories.OvercategoryOpposite
public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Opposite relative slices

Opposite identifies the actual relative undercategory comparison with the
relative overcategory comparison for the reversed diagrams. The arrow
isomorphism uses the canonical maps into both pullbacks, so trivial lifting
transfers in both directions.

[HTT Proposition 2.1.2.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L194-L204)
-/

open CategoryTheory Limits MorphismProperty Opposite
open scoped CategoryTheory.Prod

public section

universe u

namespace LeanFormalizations.Quasicategories

private theorem leftJoinExtensions_eqToHom_app_right {K X : SSet.{u}}
    {p q : K ⟶ X} (h : p = q) (d : SimplexCategoryᵒᵖ) (t : (leftJoinExtensions p).obj d) :
    ((eqToHom (congrArg leftJoinExtensions h)).app d t).right = t.right := by
  subst q
  rfl

private theorem leftJoinExtensionsPostcomp_app_right {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (d : SimplexCategoryᵒᵖ) (t : (leftJoinExtensions p).obj d) :
    ((leftJoinExtensionsPostcomp p q).app d t).right = t.right ≫ q := rfl

private theorem op_joinExtensionsPostcomp_app_right {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (d : SimplexCategoryᵒᵖ) (s : (joinExtensions p).op.obj d) :
    (SSet.opObjEquiv ((SSet.opFunctor.map (joinExtensionsPostcomp p q)).app d s)).right =
      (SSet.opObjEquiv s).right ≫ q := rfl

/-- Opposite slice duality intertwines postcomposition by the ambient map. -/
theorem joinExtensionsOpIso_postcomp {K X Y : SSet.{u}} (p : K ⟶ X) (q : X ⟶ Y) :
    SSet.opFunctor.map (joinExtensionsPostcomp p q) ≫ (joinExtensionsOpIso (p ≫ q)).hom =
      (joinExtensionsOpIso p).hom ≫
        leftJoinExtensionsPostcomp (SSet.opFunctor.map p) (SSet.opFunctor.map q) ≫
        eqToHom (congrArg leftJoinExtensions (SSet.opFunctor.map_comp p q).symm) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, joinExtensionsOpIso_hom_app_right,
    op_joinExtensionsPostcomp_app_right]
  let e := (SSet.opFunctor.map_comp p q).symm
  let a := (joinExtensionsOpIso p).hom.app d s
  let b := (leftJoinExtensionsPostcomp (SSet.opFunctor.map p) (SSet.opFunctor.map q)).app d a
  change _ = ((eqToHom (congrArg leftJoinExtensions e)).app d b).right
  rw [leftJoinExtensions_eqToHom_app_right e d b]
  change _ = ((leftJoinExtensionsPostcomp (SSet.opFunctor.map p) (SSet.opFunctor.map q)).app d a).right
  rw [leftJoinExtensionsPostcomp_app_right]
  change _ = ((joinExtensionsOpIso p).hom.app d s).right ≫ SSet.opFunctor.map q
  rw [joinExtensionsOpIso_hom_app_right]
  let t : simplicialJoin K ((SSet.stdSimplex.{u}).obj d.unop) ⟶ X := (SSet.opObjEquiv s).right
  let i := (oppositeUnderJoinSimplexIso K d.unop).inv
  change i ≫ SSet.opFunctor.map (t ≫ q) =
    (i ≫ SSet.opFunctor.map t) ≫ SSet.opFunctor.map q
  exact (congrArg (i ≫ ·) (SSet.opFunctor.map_comp t q)).trans (Category.assoc _ _ _).symm

private theorem op_joinExtensionsAssocIso_app_right {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) (d : SimplexCategoryᵒᵖ)
    (s : (joinExtensions ((k ≫ p) ≫ q)).op.obj d) :
    (SSet.opObjEquiv ((SSet.opFunctor.map (joinExtensionsAssocIso k p q).hom).app d s)).right =
      (SSet.opObjEquiv s).right := by
  change (SSet.opObjEquiv s).right ≫ 𝟙 Y = _
  exact Category.comp_id _

/-- Opposite slice duality transports the canonical reassociation of a diagram. -/
theorem joinExtensionsOpIso_assoc {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    SSet.opFunctor.map (joinExtensionsAssocIso k p q).hom ≫
        (joinExtensionsOpIso (k ≫ p ≫ q)).hom =
      (joinExtensionsOpIso ((k ≫ p) ≫ q)).hom ≫
        eqToHom (congrArg leftJoinExtensions (congrArg SSet.opFunctor.map (Category.assoc k p q))) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, joinExtensionsOpIso_hom_app_right,
    op_joinExtensionsAssocIso_app_right]
  let e := congrArg SSet.opFunctor.map (Category.assoc k p q)
  let a := (joinExtensionsOpIso ((k ≫ p) ≫ q)).hom.app d s
  change _ = ((eqToHom (congrArg leftJoinExtensions e)).app d a).right
  rw [leftJoinExtensions_eqToHom_app_right e d a]
  exact (joinExtensionsOpIso_hom_app_right _ _ _).symm

/-- Changing the fixed diagram by equality commutes with postcomposition. -/
theorem leftJoinExtensionsPostcomp_eqToHom {K X Y : SSet.{u}}
    {p p' : K ⟶ X} (h : p = p') (q : X ⟶ Y) :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsPostcomp p' q =
      leftJoinExtensionsPostcomp p q ≫
        eqToHom (congrArg leftJoinExtensions (congrArg (· ≫ q) h)) := by
  subst p'
  simp

/-- Changing the fixed diagram by equality commutes with restriction. -/
theorem leftJoinExtensionsRestrict_eqToHom {K L X : SSet.{u}}
    (k : K ⟶ L) {p p' : L ⟶ X} (h : p = p') :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsRestrict k p' =
      leftJoinExtensionsRestrict k p ≫
        eqToHom (congrArg leftJoinExtensions (congrArg (k ≫ ·) h)) := by
  subst p'
  simp

/-- The overcategory reassociation isomorphism is transport along associativity. -/
theorem leftJoinExtensionsAssocIso_hom_eqToHom {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    (leftJoinExtensionsAssocIso k p q).hom =
      eqToHom (congrArg leftJoinExtensions (Category.assoc k p q)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  apply Under.UnderMorphism.ext
  change a.right ≫ 𝟙 Y = _
  exact (Category.comp_id a.right).trans
    (leftJoinExtensions_eqToHom_app_right (Category.assoc k p q) d a).symm

local notation "O" => SSet.opFunctor

private noncomputable def alignedOppositeSlice {K X : SSet.{u}} (p : K ⟶ X)
    {p' : K.op ⟶ X.op} (h : (O).map p = p') :
    (joinExtensions p).op ≅ leftJoinExtensions p' :=
  joinExtensionsOpIso p ≪≫ eqToIso (congrArg leftJoinExtensions h)

private theorem alignedOppositeSlice_restrict {K L X : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) {p' : L.op ⟶ X.op} (h : (O).map p = p') :
    (O).map (joinExtensionsRestrict k p) ≫
        (alignedOppositeSlice (k ≫ p)
          ((O).map_comp k p |>.trans (congrArg ((O).map k ≫ ·) h))).hom =
      (alignedOppositeSlice p h).hom ≫ leftJoinExtensionsRestrict ((O).map k) p' := by
  simp only [alignedOppositeSlice, Iso.trans_hom, eqToIso.hom, ← Category.assoc]
  rw [joinExtensionsOpIso_restrict]
  simp [Category.assoc, eqToHom_trans]
  exact (leftJoinExtensionsRestrict_eqToHom ((O).map k) h).symm

private theorem alignedOppositeSlice_postcomp {K X Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) {p' : K.op ⟶ X.op} (h : (O).map p = p') :
    (O).map (joinExtensionsPostcomp p q) ≫
        (alignedOppositeSlice (p ≫ q)
          ((O).map_comp p q |>.trans (congrArg (· ≫ (O).map q) h))).hom =
      (alignedOppositeSlice p h).hom ≫ leftJoinExtensionsPostcomp p' ((O).map q) := by
  simp only [alignedOppositeSlice, Iso.trans_hom, eqToIso.hom, ← Category.assoc]
  rw [joinExtensionsOpIso_postcomp]
  simp [Category.assoc, eqToHom_trans]
  exact (leftJoinExtensionsPostcomp_eqToHom h ((O).map q)).symm

private theorem alignedOppositeSlice_assoc {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y)
    (h : (O).map ((k ≫ p) ≫ q) = ((O).map k ≫ (O).map p) ≫ (O).map q)
    (g : (O).map (k ≫ p ≫ q) = (O).map k ≫ (O).map p ≫ (O).map q) :
    (O).map (joinExtensionsAssocIso k p q).hom ≫ (alignedOppositeSlice _ g).hom =
      (alignedOppositeSlice _ h).hom ≫ (leftJoinExtensionsAssocIso ((O).map k) ((O).map p) ((O).map q)).hom := by
  simp only [alignedOppositeSlice, Iso.trans_hom, eqToIso.hom, ← Category.assoc]
  rw [joinExtensionsOpIso_assoc, leftJoinExtensionsAssocIso_hom_eqToHom]
  simp

private theorem alignedOppositeSlice_relative_first {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y)
    (h : (O).map (k ≫ p ≫ q) = (O).map k ≫ (O).map p ≫ (O).map q) :
    (O).map (joinExtensionsPostcomp (k ≫ p) q ≫ (joinExtensionsAssocIso k p q).hom) ≫
        (alignedOppositeSlice _ h).hom =
      (alignedOppositeSlice (k ≫ p) ((O).map_comp k p)).hom ≫
        (leftJoinExtensionsPostcomp ((O).map k ≫ (O).map p) ((O).map q) ≫
          (leftJoinExtensionsAssocIso ((O).map k) ((O).map p) ((O).map q)).hom) := by
  rw [Functor.map_comp, Category.assoc]
  rw [alignedOppositeSlice_assoc k p q
    (((O).map_comp (k ≫ p) q).trans (congrArg (· ≫ (O).map q) ((O).map_comp k p))) h]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (alignedOppositeSlice_postcomp (k ≫ p) q ((O).map_comp k p))).trans
      (Category.assoc _ _ _))

/-- Opposite exchanges the actual undercategory and overcategory relative comparisons. -/
noncomputable def joinExtensionsRelativeComparisonOpIso {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    Arrow.mk ((O).map (joinExtensionsRelativeComparison k p q)) ≅
      Arrow.mk (leftJoinExtensionsRelativeComparison ((O).map k) ((O).map p) ((O).map q)) := by
  let f := joinExtensionsPostcomp (k ≫ p) q ≫ (joinExtensionsAssocIso k p q).hom
  let g := joinExtensionsRestrict k (p ≫ q)
  let f' := leftJoinExtensionsPostcomp ((O).map k ≫ (O).map p) ((O).map q) ≫
    (leftJoinExtensionsAssocIso ((O).map k) ((O).map p) ((O).map q)).hom
  let g' := leftJoinExtensionsRestrict ((O).map k) ((O).map p ≫ (O).map q)
  let eD := alignedOppositeSlice p rfl
  let eA := alignedOppositeSlice (k ≫ p) ((O).map_comp k p)
  let eB := alignedOppositeSlice (p ≫ q) ((O).map_comp p q)
  let eC := alignedOppositeSlice (k ≫ p ≫ q)
    (((O).map_comp k (p ≫ q)).trans (congrArg ((O).map k ≫ ·) ((O).map_comp p q)))
  let : (O).IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hf : (O).map f ≫ eC.hom = eA.hom ≫ f' :=
    alignedOppositeSlice_relative_first k p q _
  have hg : (O).map g ≫ eC.hom = eB.hom ≫ g' :=
    alignedOppositeSlice_restrict k (p ≫ q) ((O).map_comp p q)
  let P : IsPullback ((O).map (pullback.fst f g) ≫ eA.hom)
      ((O).map (pullback.snd f g) ≫ eB.hom) f' g' :=
    ((IsPullback.of_hasPullback f g).map (O)).of_iso (Iso.refl _) eA eB eC
    (by simp only [Iso.refl_hom, Category.id_comp])
    (by simp only [Iso.refl_hom, Category.id_comp]) hf hg
  refine Arrow.isoMk eD P.isoPullback ?_
  change eD.hom ≫ leftJoinExtensionsRelativeComparison ((O).map k) ((O).map p) ((O).map q) =
    (O).map (joinExtensionsRelativeComparison k p q) ≫ P.isoPullback.hom
  apply pullback.hom_ext
  · change (eD.hom ≫ leftJoinExtensionsRelativeComparison ((O).map k) ((O).map p) ((O).map q)) ≫
        pullback.fst f' g' =
      ((O).map (joinExtensionsRelativeComparison k p q) ≫ P.isoPullback.hom) ≫ pullback.fst f' g'
    calc
      _ = eD.hom ≫ leftJoinExtensionsRestrict ((O).map k) ((O).map p) := by
        exact (Category.assoc _ _ _).trans
          (congrArg (eD.hom ≫ ·) (leftJoinExtensionsRelativeComparison_fst _ _ _))
      _ = (O).map (joinExtensionsRestrict k p) ≫ eA.hom :=
        (alignedOppositeSlice_restrict k p rfl).symm
      _ = ((O).map (joinExtensionsRelativeComparison k p q) ≫ (O).map (pullback.fst f g)) ≫ eA.hom :=
        congrArg (· ≫ eA.hom) ((congrArg (O).map (joinExtensionsRelativeComparison_fst k p q)).symm.trans
          ((O).map_comp (joinExtensionsRelativeComparison k p q) (pullback.fst f g)))
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg ((O).map (joinExtensionsRelativeComparison k p q) ≫ ·) P.isoPullback_hom_fst).symm.trans
          (Category.assoc _ _ _).symm)
  · change (eD.hom ≫ leftJoinExtensionsRelativeComparison ((O).map k) ((O).map p) ((O).map q)) ≫
        pullback.snd f' g' =
      ((O).map (joinExtensionsRelativeComparison k p q) ≫ P.isoPullback.hom) ≫ pullback.snd f' g'
    calc
      _ = eD.hom ≫ leftJoinExtensionsPostcomp ((O).map p) ((O).map q) := by
        exact (Category.assoc _ _ _).trans
          (congrArg (eD.hom ≫ ·) (leftJoinExtensionsRelativeComparison_snd _ _ _))
      _ = (O).map (joinExtensionsPostcomp p q) ≫ eB.hom :=
        (alignedOppositeSlice_postcomp p q rfl).symm
      _ = ((O).map (joinExtensionsRelativeComparison k p q) ≫ (O).map (pullback.snd f g)) ≫ eB.hom :=
        congrArg (· ≫ eB.hom) ((congrArg (O).map (joinExtensionsRelativeComparison_snd k p q)).symm.trans
          ((O).map_comp (joinExtensionsRelativeComparison k p q) (pullback.snd f g)))
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg ((O).map (joinExtensionsRelativeComparison k p q) ≫ ·) P.isoPullback_hom_snd).symm.trans
          (Category.assoc _ _ _).symm)

/-- The opposite relative target identifies the two restriction projections. -/
theorem joinExtensionsRelativeComparisonOpIso_hom_right_fst {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    (joinExtensionsRelativeComparisonOpIso k p q).hom.right ≫ pullback.fst _ _ =
      (O).map (pullback.fst (joinExtensionsPostcomp (k ≫ p) q ≫
        (joinExtensionsAssocIso k p q).hom) (joinExtensionsRestrict k (p ≫ q))) ≫
        (joinExtensionsOpIso (k ≫ p)).hom ≫
          eqToHom (congrArg leftJoinExtensions ((O).map_comp k p)) := by
  unfold joinExtensionsRelativeComparisonOpIso
  exact IsPullback.isoPullback_hom_fst _

/-- The opposite relative target identifies the two postcomposition projections. -/
theorem joinExtensionsRelativeComparisonOpIso_hom_right_snd {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    (joinExtensionsRelativeComparisonOpIso k p q).hom.right ≫ pullback.snd _ _ =
      (O).map (pullback.snd (joinExtensionsPostcomp (k ≫ p) q ≫
        (joinExtensionsAssocIso k p q).hom) (joinExtensionsRestrict k (p ≫ q))) ≫
        (joinExtensionsOpIso (p ≫ q)).hom ≫
          eqToHom (congrArg leftJoinExtensions ((O).map_comp p q)) := by
  unfold joinExtensionsRelativeComparisonOpIso
  exact IsPullback.isoPullback_hom_snd _

/-- Opposite identifies trivial lifting of the actual undercategory and overcategory comparisons. -/
theorem rlp_monomorphisms_relativeComparison_op_iff {K L X Y : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (joinExtensionsRelativeComparison k p q) ↔
      (monomorphisms SSet.{u}).rlp
        (leftJoinExtensionsRelativeComparison ((O).map k) ((O).map p) ((O).map q)) :=
  (rlp_monomorphisms_op_iff _).symm.trans
    ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (joinExtensionsRelativeComparisonOpIso k p q))

end LeanFormalizations.Quasicategories
