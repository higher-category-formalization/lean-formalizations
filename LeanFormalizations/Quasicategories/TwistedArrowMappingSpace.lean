module

public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import LeanFormalizations.Quasicategories.TwistedArrow

import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# The fixed-target comparison for twisted arrows

The collapse of the reversed block to the specified target vertex
gives the map from the ordinary point overcategory. See Lurie,
*Higher Algebra*, Proposition 5.2.1.10 and the use on fibers in the
proof of Proposition 5.2.1.11.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

open SSet AugmentedSimplexCategory

noncomputable section

private theorem tensorHomOf_comp {a b c d e f : SimplexCategory}
    (p : a ⟶ b) (q : d ⟶ e) (r : b ⟶ c) (s : e ⟶ f) :
    tensorHomOf p q ≫ tensorHomOf r s = tensorHomOf (p ≫ r) (q ≫ s) :=
  tensorHom_comp_tensorHom
    (x₁ := .of a) (y₁ := .of b) (z₁ := .of c)
    (x₂ := .of d) (y₂ := .of e) (z₂ := .of f) p q r s

private theorem inl_comp_tensorHomOf {a b c d : SimplexCategory}
    (f : a ⟶ b) (g : c ⟶ d) :
    inl' a c ≫ tensorHomOf f g = f ≫ inl' b d :=
  inl_comp_tensorHom (x₁ := .of a) (y₁ := .of b) (x₂ := .of c) (y₂ := .of d) f g

private theorem inr_comp_tensorHomOf {a b c d : SimplexCategory}
    (f : a ⟶ b) (g : c ⟶ d) :
    inr' a c ≫ tensorHomOf f g = g ≫ inr' b d :=
  inr_comp_tensorHom (x₁ := .of a) (y₁ := .of b) (x₂ := .of c) (y₂ := .of d) f g

@[implicit_reducible]
private def suffixPointOrdinal : SimplexCategory ⥤ SimplexCategory where
  obj d := tensorObjOf d ⦋0⦌
  map f := tensorHomOf f (𝟙 ⦋0⦌)
  map_id d := tensor_id (.of d) (.of ⦋0⦌)
  map_comp {a b c} f g := by
    rw [tensorHomOf_comp, Category.id_comp]

@[implicit_reducible]
private def centeredTwistedOrdinal : SimplexCategory ⥤ SimplexCategory where
  obj d := tensorObjOf (suffixPointOrdinal.obj d) d
  map f := tensorHomOf (suffixPointOrdinal.map f) (SimplexCategory.rev.map f)
  map_id d := by
    rw [suffixPointOrdinal.map_id, SimplexCategory.rev.map_id]
    exact tensor_id (.of (suffixPointOrdinal.obj d)) (.of d)
  map_comp {a b c} f g := by
    rw [suffixPointOrdinal.map_comp, SimplexCategory.rev.map_comp]
    exact (tensorHom_comp_tensorHom
      (x₁ := .of (suffixPointOrdinal.obj a)) (y₁ := .of (suffixPointOrdinal.obj b))
      (z₁ := .of (suffixPointOrdinal.obj c)) (x₂ := .of a) (y₂ := .of b)
      (z₂ := .of c) (suffixPointOrdinal.map f) (SimplexCategory.rev.map f)
      (suffixPointOrdinal.map g) (SimplexCategory.rev.map g)).symm

private def collapseToPoint (d : SimplexCategory) : d ⟶ ⦋0⦌ :=
  SimplexCategory.const d ⦋0⦌ 0

private theorem comp_collapseToPoint {a b : SimplexCategory} (f : a ⟶ b) :
    f ≫ collapseToPoint b = collapseToPoint a := by
  ext i
  rfl

private def collapseTwistedOrdinal : twistedArrowOrdinal ⟶ suffixPointOrdinal where
  app d := tensorHomOf (𝟙 d) (collapseToPoint d)
  naturality {a b} f := by
    change tensorHomOf f (SimplexCategory.rev.map f) ≫ tensorHomOf (𝟙 b) (collapseToPoint b) =
      tensorHomOf (𝟙 a) (collapseToPoint a) ≫ tensorHomOf f (𝟙 ⦋0⦌)
    rw [tensorHomOf_comp, tensorHomOf_comp]
    congr 1

private def includeSuffixPointOrdinal : suffixPointOrdinal ⟶ centeredTwistedOrdinal where
  app d := inl' (suffixPointOrdinal.obj d) d
  naturality {a b} f := by
    exact (inl_comp_tensorHom
      (x₁ := .of (suffixPointOrdinal.obj a)) (y₁ := .of (suffixPointOrdinal.obj b))
      (x₂ := .of a) (y₂ := .of b)
      (suffixPointOrdinal.map f) (SimplexCategory.rev.map f)).symm

private def includeTwistedOrdinal : twistedArrowOrdinal ⟶ centeredTwistedOrdinal where
  app d := tensorHomOf (inl' d ⦋0⦌) (𝟙 d)
  naturality {a b} f := by
    change tensorHomOf f (SimplexCategory.rev.map f) ≫ tensorHomOf (inl' b ⦋0⦌) (𝟙 b) =
      tensorHomOf (inl' a ⦋0⦌) (𝟙 a) ≫
        tensorHomOf (tensorHomOf f (𝟙 ⦋0⦌)) (SimplexCategory.rev.map f)
    rw [tensorHomOf_comp, tensorHomOf_comp]
    congr 1
    exact (inl_comp_tensorHomOf f (𝟙 ⦋0⦌)).symm

private abbrev pointOvercategory {X : SSet.{u}} (y : X _⦋0⦌) :=
  leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)

private def pointOvercategorySimplexMap {X : SSet.{u}} {y : X _⦋0⦌}
    (d : SimplexCategory) (s : (pointOvercategory y).obj (op d)) :
    SSet.stdSimplex.obj (suffixPointOrdinal.obj d) ⟶ X :=
  (simplicialJoinStdIso d.len 0).inv ≫ s.right

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategorySimplexMap_naturality {X : SSet.{u}} {y : X _⦋0⦌}
    {a b : SimplexCategory} (f : a ⟶ b) (s : (pointOvercategory y).obj (op b)) :
    pointOvercategorySimplexMap (y := y) a ((pointOvercategory y).map f.op s) =
      stdSimplex.map (suffixPointOrdinal.map f) ≫ pointOvercategorySimplexMap (y := y) b s := by
  rcases a with ⟨n⟩
  rcases b with ⟨m⟩
  change (simplicialJoinStdIso n 0).inv ≫
      (simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 Δ[0]) ≫ s.right) = _
  have e := simplicialJoinStdIso_naturality.{u} f (𝟙 ⦋0⦌)
  rw [show stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 _ from stdSimplex.map_id _] at e
  have h := congrArg (fun k ↦ (simplicialJoinStdIso n 0).inv ≫ k ≫
    (simplicialJoinStdIso m 0).inv) e
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] at h
  rw [← Category.assoc, h, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategorySimplexMap_inl {X : SSet.{u}} {y : X _⦋0⦌}
    (d : SimplexCategory) (s : (pointOvercategory y).obj (op d)) :
    stdSimplex.map (inl' d ⦋0⦌) ≫ pointOvercategorySimplexMap (y := y) d s =
      simplicialJoinInl (stdSimplex.obj d) Δ[0] ≫ s.right := by
  rcases d with ⟨n⟩
  change stdSimplex.map (inl' ⦋n⦌ ⦋0⦌) ≫ (simplicialJoinStdIso n 0).inv ≫ s.right = _
  rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategorySimplexMap_inr {X : SSet.{u}} {y : X _⦋0⦌}
    (d : SimplexCategory) (s : (pointOvercategory y).obj (op d)) :
    stdSimplex.map (inr' d ⦋0⦌) ≫ pointOvercategorySimplexMap (y := y) d s = SSet.const y := by
  rcases d with ⟨n⟩
  change stdSimplex.map (inr' ⦋n⦌ ⦋0⦌) ≫ (simplicialJoinStdIso n 0).inv ≫ s.right = _
  rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id_assoc]
  exact Under.w s

private def collapseOvercategorySimplex {X : SSet.{u}} {y : X _⦋0⦌}
    (d : SimplexCategory) (s : (pointOvercategory y).obj (op d)) :
    (twistedArrow X).obj (op d) :=
  SSet.yonedaEquiv (X := X) (n := twistedArrowOrdinal.obj d)
    (stdSimplex.map (collapseTwistedOrdinal.app d) ≫ pointOvercategorySimplexMap (y := y) d s)

set_option backward.isDefEq.respectTransparency false in
private theorem collapseOvercategorySimplex_naturality {X : SSet.{u}} {y : X _⦋0⦌}
    {a b : SimplexCategory} (f : a ⟶ b) (s : (pointOvercategory y).obj (op b)) :
    collapseOvercategorySimplex (y := y) a ((pointOvercategory y).map f.op s) =
      (twistedArrow X).map f.op (collapseOvercategorySimplex (y := y) b s) := by
  change SSet.yonedaEquiv (stdSimplex.map (collapseTwistedOrdinal.app a) ≫
      pointOvercategorySimplexMap (y := y) a ((pointOvercategory y).map f.op s)) =
    X.map (twistedArrowOrdinal.map f).op
      (SSet.yonedaEquiv (stdSimplex.map (collapseTwistedOrdinal.app b) ≫
        pointOvercategorySimplexMap (y := y) b s))
  rw [pointOvercategorySimplexMap_naturality]
  simp only [SSet.yonedaEquiv_naturality, ← Category.assoc, ← Functor.map_comp]
  rw [collapseTwistedOrdinal.naturality]

/-- Collapse the reversed block of a twisted simplex to the tip of an
actual point overcategory simplex. -/
def pointOvercategoryToTwistedArrow {X : SSet.{u}} (y : X _⦋0⦌) :
    leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ⟶ twistedArrow X where
  app d := ↾fun s ↦ collapseOvercategorySimplex (y := y) d.unop s
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    exact collapseOvercategorySimplex_naturality (y := y) f.unop

set_option backward.isDefEq.respectTransparency false in
theorem pointOvercategoryToTwistedArrow_source {X : SSet.{u}} (y : X _⦋0⦌) :
    pointOvercategoryToTwistedArrow y ≫ twistedArrowSource X =
      leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change X.map (inl' d.unop d.unop).op (SSet.yonedaEquiv
      (stdSimplex.map (collapseTwistedOrdinal.app d.unop) ≫ pointOvercategorySimplexMap (y := y) d.unop s)) =
    SSet.yonedaEquiv (simplicialJoinInl (stdSimplex.obj d.unop) Δ[0] ≫ s.right)
  simp only [SSet.yonedaEquiv_naturality, ← Category.assoc, ← Functor.map_comp]
  change SSet.yonedaEquiv
      (stdSimplex.map (inl' d.unop d.unop ≫ tensorHomOf (𝟙 d.unop) (collapseToPoint d.unop)) ≫
        pointOvercategorySimplexMap (y := y) d.unop s) = _
  rw [inl_comp_tensorHomOf, Category.id_comp, pointOvercategorySimplexMap_inl]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem pointOvercategoryToTwistedArrow_target {X : SSet.{u}} (y : X _⦋0⦌) :
    pointOvercategoryToTwistedArrow y ≫ twistedArrowTarget X =
      SSet.const (SSet.opObjEquiv.symm y) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply SSet.opObjEquiv.injective
  change SSet.opObjEquiv ((twistedArrowTarget X).app d
      ((pointOvercategoryToTwistedArrow y).app d s)) =
    SSet.opObjEquiv ((SSet.const (SSet.opObjEquiv.symm y) : pointOvercategory y ⟶ X.op).app d s)
  rw [twistedArrowTarget_app]
  change X.map (inr' d.unop d.unop).op (SSet.yonedaEquiv
      (stdSimplex.map (collapseTwistedOrdinal.app d.unop) ≫ pointOvercategorySimplexMap (y := y) d.unop s)) =
    SSet.opObjEquiv (SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv.symm y)))
  simp only [SSet.yonedaEquiv_naturality, ← Category.assoc, ← Functor.map_comp]
  change SSet.yonedaEquiv
      (stdSimplex.map (inr' d.unop d.unop ≫ tensorHomOf (𝟙 d.unop) (collapseToPoint d.unop)) ≫
        pointOvercategorySimplexMap (y := y) d.unop s) = _
  rw [inr_comp_tensorHomOf, Functor.map_comp, Category.assoc, pointOvercategorySimplexMap_inr,
    SSet.comp_const, SSet.opObjEquiv_yonedaEquiv_const, Equiv.apply_symm_apply]

@[implicit_reducible]
private def prefixPointReversedOrdinal : SimplexCategory ⥤ SimplexCategory where
  obj d := tensorObjOf ⦋0⦌ d
  map f := tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.rev.map f)
  map_id d := by
    rw [SimplexCategory.rev.map_id]
    exact tensor_id (.of ⦋0⦌) (.of d)
  map_comp {a b c} f g := by
    rw [SimplexCategory.rev.map_comp, tensorHomOf_comp, Category.id_comp]

private def includeCenteredTargetOrdinal : prefixPointReversedOrdinal ⟶ centeredTwistedOrdinal where
  app d := tensorHomOf (inr' d ⦋0⦌) (𝟙 d)
  naturality {a b} f := by
    change tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.rev.map f) ≫
      tensorHomOf (inr' b ⦋0⦌) (𝟙 b) =
        tensorHomOf (inr' a ⦋0⦌) (𝟙 a) ≫
          tensorHomOf (tensorHomOf f (𝟙 ⦋0⦌)) (SimplexCategory.rev.map f)
    rw [tensorHomOf_comp, tensorHomOf_comp]
    congr 1
    exact (inr_comp_tensorHomOf f (𝟙 ⦋0⦌)).symm

@[implicit_reducible]
private def centeredTwistedArrow (X : SSet.{u}) : SSet.{u} :=
  centeredTwistedOrdinal.op ⋙ X

private def centeredTwistedTargetSimplex {X : SSet.{u}} {d : SimplexCategory}
    (s : (centeredTwistedArrow X).obj (op d)) :
    X.obj (op (prefixPointReversedOrdinal.obj d)) :=
  X.map (includeCenteredTargetOrdinal.app d).op s

private def constantOrdinalSimplex {X : SSet.{u}} (y : X _⦋0⦌) (d : SimplexCategory) :
    X.obj (op d) :=
  X.map (collapseToPoint d).op y

private theorem map_constantOrdinalSimplex {X : SSet.{u}} (y : X _⦋0⦌)
    {a b : SimplexCategory} (f : a ⟶ b) :
    X.map f.op (constantOrdinalSimplex y b) = constantOrdinalSimplex y a := by
  change X.map f.op (X.map (collapseToPoint b).op y) = X.map (collapseToPoint a).op y
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, comp_collapseToPoint]

set_option backward.isDefEq.respectTransparency false in
private def centeredFixedTarget {X : SSet.{u}} (y : X _⦋0⦌) :
    (centeredTwistedArrow X).Subcomplex where
  obj d := {s | centeredTwistedTargetSimplex s =
    constantOrdinalSimplex y (prefixPointReversedOrdinal.obj d.unop)}
  map {a b} f s hs := by
    change X.obj (op (centeredTwistedOrdinal.obj a.unop)) at s
    change centeredTwistedTargetSimplex s =
      constantOrdinalSimplex y (prefixPointReversedOrdinal.obj a.unop) at hs
    change X.map (includeCenteredTargetOrdinal.app b.unop).op
        (X.map (centeredTwistedOrdinal.map f.unop).op s) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      ← includeCenteredTargetOrdinal.naturality, op_comp, Functor.map_comp,
      ConcreteCategory.comp_apply]
    exact (congrArg (X.map (prefixPointReversedOrdinal.map f.unop).op) hs).trans
      (map_constantOrdinalSimplex y _)

private theorem map_ordinal_comp_apply {X : SSet.{u}} {a b c : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) (s : X.obj (op c)) :
    X.map f.op (X.map g.op s) = X.map (f ≫ g).op s := by
  rw [op_comp, X.map_comp]
  rfl

private theorem includeTwistedOrdinal_right (d : SimplexCategory) :
    inr' d d ≫ includeTwistedOrdinal.app d =
      inr' ⦋0⦌ d ≫ includeCenteredTargetOrdinal.app d := by
  change inr' d d ≫ tensorHomOf (inl' d ⦋0⦌) (𝟙 d) =
    inr' ⦋0⦌ d ≫ tensorHomOf (inr' d ⦋0⦌) (𝟙 d)
  rw [inr_comp_tensorHomOf, inr_comp_tensorHomOf]

private theorem includeSuffixPointOrdinal_tip (d : SimplexCategory) :
    inr' d ⦋0⦌ ≫ includeSuffixPointOrdinal.app d =
      inl' ⦋0⦌ d ≫ includeCenteredTargetOrdinal.app d := by
  change inr' d ⦋0⦌ ≫ inl' (suffixPointOrdinal.obj d) d =
    inl' ⦋0⦌ d ≫ tensorHomOf (inr' d ⦋0⦌) (𝟙 d)
  rw [inl_comp_tensorHomOf]
  rfl

private def centeredForgetTip {X : SSet.{u}} (y : X _⦋0⦌) :
    (centeredFixedTarget y : SSet.{u}) ⟶ twistedArrow X :=
  (centeredFixedTarget y).ι ≫ Functor.whiskerRight (NatTrans.op includeTwistedOrdinal) X

set_option backward.isDefEq.respectTransparency false in
private theorem centeredForgetTip_target {X : SSet.{u}} (y : X _⦋0⦌) :
    centeredForgetTip y ≫ twistedArrowTarget X = SSet.const (SSet.opObjEquiv.symm y) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply SSet.opObjEquiv.injective
  change SSet.opObjEquiv ((twistedArrowTarget X).app d ((centeredForgetTip y).app d s)) = _
  rw [twistedArrowTarget_app]
  change X.map (inr' d.unop d.unop).op (X.map (includeTwistedOrdinal.app d.unop).op s.val) =
    SSet.opObjEquiv (SSet.yonedaEquiv (SSet.const (SSet.opObjEquiv.symm y)))
  have h : X.map (includeCenteredTargetOrdinal.app d.unop).op s.val =
      constantOrdinalSimplex y (prefixPointReversedOrdinal.obj d.unop) := s.property
  erw [map_ordinal_comp_apply (inr' d.unop d.unop) (includeTwistedOrdinal.app d.unop) s.val,
    includeTwistedOrdinal_right,
    ← map_ordinal_comp_apply (inr' ⦋0⦌ d.unop) (includeCenteredTargetOrdinal.app d.unop) s.val,
    h, map_constantOrdinalSimplex, SSet.opObjEquiv_yonedaEquiv_const, Equiv.apply_symm_apply]
  rfl


private def centeredForgetBlockMap {X : SSet.{u}} {y : X _⦋0⦌}
    (d : SimplexCategory) (s : (centeredFixedTarget y : SSet.{u}).obj (op d)) :
    simplicialJoin (stdSimplex.obj d) Δ[0] ⟶ X :=
  (simplicialJoinStdIso d.len 0).hom ≫
    SSet.yonedaEquiv.symm (X.map (includeSuffixPointOrdinal.app d).op s.val)

set_option backward.isDefEq.respectTransparency false in
private theorem centeredForgetBlockMap_tip {X : SSet.{u}} {y : X _⦋0⦌}
    (d : SimplexCategory) (s : (centeredFixedTarget y : SSet.{u}).obj (op d)) :
    simplicialJoinInr (stdSimplex.obj d) Δ[0] ≫ centeredForgetBlockMap (y := y) d s =
      SSet.const y := by
  rcases d with ⟨n⟩
  change simplicialJoinInr Δ[n] Δ[0] ≫ (simplicialJoinStdIso n 0).hom ≫
      SSet.yonedaEquiv.symm (X.map (includeSuffixPointOrdinal.app ⦋n⦌).op s.val) =
    SSet.const y
  erw [← Category.assoc, simplicialJoinStdIso_inr,
    SSet.yonedaEquiv_symm_naturality_left (inr' ⦋n⦌ ⦋0⦌)
      (X.map (includeSuffixPointOrdinal.app ⦋n⦌).op s.val)]
  have h : X.map (includeCenteredTargetOrdinal.app ⦋n⦌).op s.val =
      constantOrdinalSimplex y (prefixPointReversedOrdinal.obj ⦋n⦌) := s.property
  erw [map_ordinal_comp_apply (inr' ⦋n⦌ ⦋0⦌) (includeSuffixPointOrdinal.app ⦋n⦌) s.val,
    includeSuffixPointOrdinal_tip,
    ← map_ordinal_comp_apply (inl' ⦋0⦌ ⦋n⦌) (includeCenteredTargetOrdinal.app ⦋n⦌) s.val,
    h, map_constantOrdinalSimplex]
  have hid : collapseToPoint ⦋0⦌ = 𝟙 ⦋0⦌ := by decide
  rw [constantOrdinalSimplex, hid, op_id, X.map_id]
  exact SSet.yonedaEquiv_symm_zero y

private def centeredForgetBlockSimplex {X : SSet.{u}} {y : X _⦋0⦌}
    (d : SimplexCategory) (s : (centeredFixedTarget y : SSet.{u}).obj (op d)) :
    (pointOvercategory y).obj (op d) :=
  (leftJoinExtensionsSimplexEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) d).symm
    ⟨centeredForgetBlockMap (y := y) d s, centeredForgetBlockMap_tip (y := y) d s⟩

set_option backward.isDefEq.respectTransparency false in
private theorem centeredForgetBlock_naturality {X : SSet.{u}} {y : X _⦋0⦌}
    {a b : SimplexCategory} (f : a ⟶ b) (s : (centeredFixedTarget y : SSet.{u}).obj (op b)) :
    centeredForgetBlockSimplex (y := y) a ((centeredFixedTarget y : SSet.{u}).map f.op s) =
    (pointOvercategory y).map f.op (centeredForgetBlockSimplex (y := y) b s) := by
  rcases a with ⟨n⟩
  rcases b with ⟨m⟩
  apply Under.UnderMorphism.ext
  change (simplicialJoinStdIso n 0).hom ≫ SSet.yonedaEquiv.symm
        (X.map (includeSuffixPointOrdinal.app ⦋n⦌).op
          (X.map (centeredTwistedOrdinal.map f).op s.val)) =
    simplicialJoinBifunctor.map (stdSimplex.map f ×ₘ 𝟙 Δ[0]) ≫
      (simplicialJoinStdIso m 0).hom ≫ SSet.yonedaEquiv.symm
        (X.map (includeSuffixPointOrdinal.app ⦋m⦌).op s.val)
  have e := simplicialJoinStdIso_naturality.{u} f (𝟙 ⦋0⦌)
  rw [show stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 _ from stdSimplex.map_id _] at e
  erw [← Category.assoc, e, Category.assoc,
    SSet.yonedaEquiv_symm_naturality_left (suffixPointOrdinal.map f)
      (X.map (includeSuffixPointOrdinal.app ⦋m⦌).op s.val)]
  erw [map_ordinal_comp_apply (includeSuffixPointOrdinal.app ⦋n⦌)
      (centeredTwistedOrdinal.map f) s.val,
    map_ordinal_comp_apply (suffixPointOrdinal.map f) (includeSuffixPointOrdinal.app ⦋m⦌) s.val,
    includeSuffixPointOrdinal.naturality f]
  rfl

private def centeredForgetBlock {X : SSet.{u}} (y : X _⦋0⦌) :
    (centeredFixedTarget y : SSet.{u}) ⟶ pointOvercategory y where
  app d := ↾fun s ↦ centeredForgetBlockSimplex (y := y) d.unop s
  naturality {_ _} f := ConcreteCategory.hom_ext _ _ (centeredForgetBlock_naturality (y := y) f.unop)


open MonoidalCategory in
private def centeredAssoc (d : SimplexCategory) :
    centeredTwistedOrdinal.obj d ⟶ tensorObjOf d (prefixPointReversedOrdinal.obj d) :=
  WithInitial.down ((α_ (WithInitial.of d) (WithInitial.of ⦋0⦌) (WithInitial.of d)).hom)

private def collapseCenteredApp (d : SimplexCategory) :
    centeredTwistedOrdinal.obj d ⟶ suffixPointOrdinal.obj d :=
  centeredAssoc d ≫ tensorHomOf (𝟙 d) (collapseToPoint (prefixPointReversedOrdinal.obj d))

private theorem collapseCenteredApp_left (d : SimplexCategory) :
    inl' d ⦋0⦌ ≫ includeSuffixPointOrdinal.app d ≫ collapseCenteredApp d = inl' d ⦋0⦌ := by
  have h : inl' d ⦋0⦌ ≫ inl' (suffixPointOrdinal.obj d) d ≫ centeredAssoc d =
      inl' d (prefixPointReversedOrdinal.obj d) :=
    inl_comp_inl_comp_associator (.of d) (.of ⦋0⦌) (.of d)
  change inl' d ⦋0⦌ ≫ inl' (suffixPointOrdinal.obj d) d ≫
      centeredAssoc d ≫ tensorHomOf (𝟙 d) (collapseToPoint (prefixPointReversedOrdinal.obj d)) = _
  erw [← Category.assoc (inl' (suffixPointOrdinal.obj d) d), ← Category.assoc, h,
    inl_comp_tensorHomOf, Category.id_comp]

private theorem collapseCenteredApp_right (d : SimplexCategory) :
    inr' (suffixPointOrdinal.obj d) d ≫ collapseCenteredApp d =
      collapseToPoint d ≫ inr' d ⦋0⦌ := by
  have h : inr' (suffixPointOrdinal.obj d) d ≫ centeredAssoc d =
      inr' ⦋0⦌ d ≫ inr' d (prefixPointReversedOrdinal.obj d) :=
    inr_comp_associator (.of d) (.of ⦋0⦌) (.of d)
  change _ ≫ centeredAssoc d ≫ tensorHomOf (𝟙 d) (collapseToPoint (prefixPointReversedOrdinal.obj d)) = _
  erw [← Category.assoc, h, Category.assoc, inr_comp_tensorHomOf, ← Category.assoc,
    comp_collapseToPoint]

private theorem collapseCenteredApp_tip (d : SimplexCategory) :
    inr' d ⦋0⦌ ≫ includeSuffixPointOrdinal.app d ≫ collapseCenteredApp d = inr' d ⦋0⦌ := by
  have h : inr' d ⦋0⦌ ≫ inl' (suffixPointOrdinal.obj d) d ≫ centeredAssoc d =
      inl' ⦋0⦌ d ≫ inr' d (prefixPointReversedOrdinal.obj d) :=
    inr_comp_inl_comp_associator (.of d) (.of ⦋0⦌) (.of d)
  have hid : collapseToPoint ⦋0⦌ = 𝟙 ⦋0⦌ := by decide
  change inr' d ⦋0⦌ ≫ inl' (suffixPointOrdinal.obj d) d ≫
      centeredAssoc d ≫ tensorHomOf (𝟙 d) (collapseToPoint (prefixPointReversedOrdinal.obj d)) = _
  erw [← Category.assoc (inl' (suffixPointOrdinal.obj d) d), ← Category.assoc, h,
    Category.assoc, inr_comp_tensorHomOf, ← Category.assoc, comp_collapseToPoint, hid, Category.id_comp]

private theorem collapseCenteredApp_section (d : SimplexCategory) :
    includeSuffixPointOrdinal.app d ≫ collapseCenteredApp d = 𝟙 (suffixPointOrdinal.obj d) := by
  apply tensorObj_hom_ext (x := .of d) (y := .of ⦋0⦌) (z := .of (suffixPointOrdinal.obj d))
  · exact (collapseCenteredApp_left d).trans (Category.comp_id _).symm
  · exact (collapseCenteredApp_tip d).trans (Category.comp_id _).symm


private def collapseCenteredOrdinal : centeredTwistedOrdinal ⟶ suffixPointOrdinal where
  app := collapseCenteredApp
  naturality {a b} f := by
    apply tensorObj_hom_ext (x := .of (suffixPointOrdinal.obj a)) (y := .of a)
      (z := .of (suffixPointOrdinal.obj b))
    · change includeSuffixPointOrdinal.app a ≫ centeredTwistedOrdinal.map f ≫ collapseCenteredApp b =
        includeSuffixPointOrdinal.app a ≫ collapseCenteredApp a ≫ suffixPointOrdinal.map f
      erw [← Category.assoc, ← includeSuffixPointOrdinal.naturality, Category.assoc,
        collapseCenteredApp_section, Category.comp_id, ← Category.assoc, collapseCenteredApp_section,
        Category.id_comp]
    · change inr' (suffixPointOrdinal.obj a) a ≫
          tensorHomOf (suffixPointOrdinal.map f) (SimplexCategory.rev.map f) ≫ collapseCenteredApp b =
        inr' (suffixPointOrdinal.obj a) a ≫ collapseCenteredApp a ≫ tensorHomOf f (𝟙 ⦋0⦌)
      erw [← Category.assoc, inr_comp_tensorHomOf, Category.assoc, collapseCenteredApp_right,
        ← Category.assoc, comp_collapseToPoint (SimplexCategory.rev.map f),
        ← Category.assoc (inr' (suffixPointOrdinal.obj a) a) (collapseCenteredApp a),
        collapseCenteredApp_right a,
        Category.assoc, inr_comp_tensorHomOf, Category.id_comp]
      rfl

private theorem collapseCenteredOrdinal_forgetTip (d : SimplexCategory) :
    includeTwistedOrdinal.app d ≫ collapseCenteredOrdinal.app d = collapseTwistedOrdinal.app d := by
  apply tensorObj_hom_ext (x := .of d) (y := .of d) (z := .of (suffixPointOrdinal.obj d))
  · change inl' d d ≫ tensorHomOf (inl' d ⦋0⦌) (𝟙 d) ≫ collapseCenteredApp d =
      inl' d d ≫ tensorHomOf (𝟙 d) (collapseToPoint d)
    erw [← Category.assoc, inl_comp_tensorHomOf, Category.assoc, collapseCenteredApp_left,
      inl_comp_tensorHomOf, Category.id_comp]
  · change inr' d d ≫ tensorHomOf (inl' d ⦋0⦌) (𝟙 d) ≫ collapseCenteredApp d =
      inr' d d ≫ tensorHomOf (𝟙 d) (collapseToPoint d)
    erw [← Category.assoc, inr_comp_tensorHomOf, Category.id_comp, collapseCenteredApp_right,
      inr_comp_tensorHomOf]

private theorem collapseCenteredOrdinal_forgetSuffix (d : SimplexCategory) :
    includeCenteredTargetOrdinal.app d ≫ collapseCenteredOrdinal.app d =
      collapseToPoint (prefixPointReversedOrdinal.obj d) ≫ inr' d ⦋0⦌ := by
  apply tensorObj_hom_ext (x := .of ⦋0⦌) (y := .of d) (z := .of (suffixPointOrdinal.obj d))
  · change inl' ⦋0⦌ d ≫ tensorHomOf (inr' d ⦋0⦌) (𝟙 d) ≫ collapseCenteredApp d =
      inl' ⦋0⦌ d ≫ collapseToPoint (prefixPointReversedOrdinal.obj d) ≫ inr' d ⦋0⦌
    erw [← Category.assoc, inl_comp_tensorHomOf, Category.assoc, collapseCenteredApp_tip,
      ← Category.assoc, comp_collapseToPoint]
    have hid : collapseToPoint ⦋0⦌ = 𝟙 ⦋0⦌ := by decide
    erw [hid, Category.id_comp]
  · change inr' ⦋0⦌ d ≫ tensorHomOf (inr' d ⦋0⦌) (𝟙 d) ≫ collapseCenteredApp d =
      inr' ⦋0⦌ d ≫ collapseToPoint (prefixPointReversedOrdinal.obj d) ≫ inr' d ⦋0⦌
    erw [← Category.assoc, inr_comp_tensorHomOf, Category.id_comp, collapseCenteredApp_right d,
      ← Category.assoc (inr' ⦋0⦌ d) (collapseToPoint (prefixPointReversedOrdinal.obj d)),
      comp_collapseToPoint (inr' ⦋0⦌ d)]

set_option backward.isDefEq.respectTransparency false in
private def centeredSectionSimplex {X : SSet.{u}} {y : X _⦋0⦌}
    (d : SimplexCategory) (s : (pointOvercategory y).obj (op d)) :
    (centeredFixedTarget y : SSet.{u}).obj (op d) := by
  refine ⟨X.map (collapseCenteredOrdinal.app d).op
    (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) d s)), ?_⟩
  change X.map (includeCenteredTargetOrdinal.app d).op
    (X.map (collapseCenteredOrdinal.app d).op
      (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) d s))) =
      X.map (collapseToPoint (prefixPointReversedOrdinal.obj d)).op y
  rw [map_ordinal_comp_apply, collapseCenteredOrdinal_forgetSuffix,
    ← map_ordinal_comp_apply, SSet.yonedaEquiv_naturality, pointOvercategorySimplexMap_inr]
  congr 1
  exact (SSet.yonedaEquiv.symm_apply_eq.mp (SSet.yonedaEquiv_symm_zero y)).symm

set_option backward.isDefEq.respectTransparency false in
private def centeredSection {X : SSet.{u}} (y : X _⦋0⦌) :
    pointOvercategory y ⟶ (centeredFixedTarget y : SSet.{u}) where
  app d := ↾fun s ↦ centeredSectionSimplex (y := y) d.unop s
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    change X.map (collapseCenteredOrdinal.app b.unop).op
      (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) b.unop
        ((pointOvercategory y).map f.unop.op s))) =
      X.map (centeredTwistedOrdinal.map f.unop).op
        (X.map (collapseCenteredOrdinal.app a.unop).op
          (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) a.unop s)))
    rw [pointOvercategorySimplexMap_naturality, ← SSet.yonedaEquiv_naturality,
      map_ordinal_comp_apply, map_ordinal_comp_apply, collapseCenteredOrdinal.naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem centeredSection_forgetTip {X : SSet.{u}} (y : X _⦋0⦌) :
    centeredSection y ≫ centeredForgetTip y = pointOvercategoryToTwistedArrow y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  change X.map (includeTwistedOrdinal.app d.unop).op
      (X.map (collapseCenteredOrdinal.app d.unop).op
        (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) d.unop s))) =
    SSet.yonedaEquiv (stdSimplex.map (collapseTwistedOrdinal.app d.unop) ≫
      pointOvercategorySimplexMap (y := y) d.unop s)
  rw [map_ordinal_comp_apply, collapseCenteredOrdinal_forgetTip, SSet.yonedaEquiv_naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem centeredSection_forgetBlock {X : SSet.{u}} (y : X _⦋0⦌) :
    centeredSection y ≫ centeredForgetBlock y = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  apply Under.UnderMorphism.ext
  change (simplicialJoinStdIso d.unop.len 0).hom ≫ SSet.yonedaEquiv.symm
    (X.map (includeSuffixPointOrdinal.app d.unop).op
      (X.map (collapseCenteredApp d.unop).op
        (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) d.unop s)))) = s.right
  rw [map_ordinal_comp_apply, collapseCenteredApp_section, op_id, X.map_id]
  change _ ≫ SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) d.unop s)) = _
  rw [Equiv.symm_apply_apply, pointOvercategorySimplexMap, Iso.hom_inv_id_assoc]

end

end LeanFormalizations.Quasicategories
