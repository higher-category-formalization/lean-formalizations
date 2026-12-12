module

import all LeanFormalizations.Quasicategories.TwistedArrowCenteredGluing
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFaces
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.TwistedArrowHorn

/-!
# Boundary lifting for the two centered restrictions

The values on the part of each prescribed simplex lying over the target
follow from the point condition on that simplex.
-/

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary

open SSet AugmentedSimplexCategory MorphismProperty

noncomputable section

variable {X : SSet.{u}} {y : X _⦋0⦌} {n : ℕ}

private def sliceValue (d : SimplexCategory) (v : (pointOvercategory y).obj (op d)) :
    X.obj (op (suffixPointOrdinal.obj d)) :=
  SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) d v)

set_option backward.isDefEq.respectTransparency false in
private theorem sliceValue_forget (d : SimplexCategory)
    (z : (centeredFixedTarget y : SSet.{u}).obj (op d)) :
    sliceValue (y := y) d ((centeredForgetBlock y).app _ z) =
      X.map (includeSuffixPointOrdinal.app d).op z.val := by
  change SSet.yonedaEquiv ((simplicialJoinStdIso d.len 0).inv ≫
    (simplicialJoinStdIso d.len 0).hom ≫ SSet.yonedaEquiv.symm
      (X.map (includeSuffixPointOrdinal.app d).op z.val)) = _
  rw [Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

private theorem sliceValue_injective (d : SimplexCategory) :
    Function.Injective (sliceValue (y := y) d) := by
  intro v w h
  apply Under.UnderMorphism.ext
  exact (cancel_epi (simplicialJoinStdIso d.len 0).inv).1 (SSet.yonedaEquiv.injective h)

private theorem slice_factor {d : SimplexCategory} (a : d ⟶ suffixPointOrdinal.obj ⦋n⦌)
    (h : ¬ ∃ i, left i ∈ Set.range (a ≫ includeSuffixPointOrdinal.app ⦋n⦌).toOrderHom) :
    a = collapseToPoint d ≫ inr' ⦋n⦌ ⦋0⦌ := by
  ext j : 3
  apply Fin.ext
  change (a.toOrderHom j).val = ((inr' ⦋n⦌ ⦋0⦌).toOrderHom 0).val
  rw [inr'_eval]
  change (a.toOrderHom j).val = n + 1 + 0
  have he : (a.toOrderHom j).val < n + 1 + 1 := (a.toOrderHom j).isLt
  by_contra hn
  apply h
  refine ⟨⟨(a.toOrderHom j).val, by change _ < n + 1; omega⟩, j, Fin.ext ?_⟩
  exact suffix_val ⦋n⦌ _

set_option backward.isDefEq.respectTransparency false in
private def sliceData
    (b : (SSet.boundary.{u} n : SSet.{u}) ⟶ (centeredFixedTarget y : SSet.{u}))
    (v : (Δ[n] : SSet.{u}) ⟶ pointOvercategory y)
    (sq : CommSq b (SSet.boundary n).ι (centeredForgetBlock y) v) : Data .slice n y where
  bd := b
  top := sliceValue (y := y) _ (SSet.yonedaEquiv v)
  side {e} f hf := by
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op e))
      ⟨stdSimplex.objEquiv.symm f, hf⟩
    change (centeredForgetBlock y).app _ (b.app _ ⟨_, hf⟩) = v.app _ (stdSimplex.objEquiv.symm f) at he
    change X.map (includeSuffixPointOrdinal.app e).op (bdValue b f hf) =
      X.map (suffixPointOrdinal.map f).op (sliceValue (y := y) _ (SSet.yonedaEquiv v))
    refine (sliceValue_forget e (b.app _ ⟨_, hf⟩)).symm.trans ?_
    rw [he, ← SSet.yonedaEquiv_map, ← SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_naturality]
    unfold sliceValue
    rw [pointOvercategorySimplexMap_naturality, SSet.yonedaEquiv_naturality]
  suffix {d} a h := by
    change d ⟶ suffixPointOrdinal.obj ⦋n⦌ at a
    rw [slice_factor a h]
    change X.map (collapseToPoint d ≫ inr' ⦋n⦌ ⦋0⦌).op
      (SSet.yonedaEquiv (pointOvercategorySimplexMap (y := y) _ (SSet.yonedaEquiv v))) = _
    rw [SSet.yonedaEquiv_naturality, Functor.map_comp, Category.assoc,
      pointOvercategorySimplexMap_inr, SSet.comp_const]
    rfl

private theorem rlp_block [X.Quasicategory] (y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (centeredForgetBlock y) := by
  rw [SSet.rlp_monomorphisms]
  rintro A B i ⟨n⟩
  constructor
  intro b v sq
  obtain ⟨z, hz, hb⟩ := (sliceData b v sq).filler
  refine ⟨⟨⟨SSet.yonedaEquiv.symm z, hb, ?_⟩⟩⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  apply sliceValue_injective
  rw [sliceValue_forget]
  exact hz

private abbrev targetConst (y : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X.op :=
  SSet.const (SSet.opObjEquiv.symm y)

private abbrev targetFiber (y : X _⦋0⦌) :=
  pullback (twistedArrowTarget X) (targetConst y)

private def tip (y : X _⦋0⦌) : (centeredFixedTarget y : SSet.{u}) ⟶ targetFiber y :=
  (homFiberAtVertexEquiv (twistedArrowTarget X) (SSet.opObjEquiv.symm y)).symm
    ⟨centeredForgetTip y, centeredForgetTip_target y⟩

private theorem tip_fst (y : X _⦋0⦌) :
    tip y ≫ pullback.fst _ _ = centeredForgetTip y :=
  pullback.lift_fst _ _ _

open TwistedArrowHorn (simplex_factors_through_mono inr_mono left_or_right inr_rev_apply)

private theorem twisted_factor {d : SimplexCategory} (a : d ⟶ twistedArrowOrdinal.obj ⦋n⦌)
    (h : ¬ ∃ i, left i ∈ Set.range (a ≫ includeTwistedOrdinal.app ⦋n⦌).toOrderHom) :
    ∃ p : d ⟶ ⦋n⦌, p ≫ inr' ⦋n⦌ ⦋n⦌ = a := by
  let : Mono (inr' ⦋n⦌ ⦋n⦌) := inr_mono _
  apply simplex_factors_through_mono
  rintro _ ⟨j, hj⟩
  rcases left_or_right (n := n) (a.toOrderHom j) with ⟨i, hi⟩ | ⟨i, hi⟩
  · apply (h _).elim
    exact ⟨i, j, (congrArg (includeTwistedOrdinal.app ⦋n⦌).toOrderHom hi.symm).trans
      (tip_left ⦋n⦌ i)⟩
  · exact ⟨i.rev, (inr_rev_apply (d := ⦋n⦌) i).trans (hi.trans hj)⟩

set_option backward.isDefEq.respectTransparency false in
private def twistedData
    (b : (SSet.boundary.{u} n : SSet.{u}) ⟶ (centeredFixedTarget y : SSet.{u}))
    (v : (Δ[n] : SSet.{u}) ⟶ twistedArrow X)
    (sq : CommSq b (SSet.boundary n).ι (centeredForgetTip y) v)
    (hv : v ≫ twistedArrowTarget X = SSet.const (SSet.opObjEquiv.symm y)) :
    Data .twisted n y where
  bd := b
  top := SSet.yonedaEquiv (X := twistedArrow X) v
  side {e} f hf := by
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op e))
      ⟨stdSimplex.objEquiv.symm f, hf⟩
    change _ = (twistedArrow X).map f.op (SSet.yonedaEquiv v)
    rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    exact he
  suffix {d} a h := by
    obtain ⟨p, rfl⟩ := twisted_factor a h
    have ht := congrArg (fun k ↦ SSet.opObjEquiv (SSet.yonedaEquiv k)) hv
    rw [SSet.yonedaEquiv_comp, twistedArrowTarget_app,
      SSet.opObjEquiv_yonedaEquiv_const, Equiv.apply_symm_apply] at ht
    change X.map (inr' ⦋n⦌ ⦋n⦌).op (SSet.yonedaEquiv (X := twistedArrow X) v) = constantOrdinalSimplex y ⦋n⦌ at ht
    rw [← map_ordinal_comp_apply]
    exact (congrArg (X.map p.op) ht).trans (map_constantOrdinalSimplex y p)

private theorem rlp_tip [X.Quasicategory] (y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (tip y) := by
  rw [SSet.rlp_monomorphisms]
  rintro A B i ⟨n⟩
  constructor
  intro b v sq
  let w := v ≫ pullback.fst _ _
  have sw : CommSq b (SSet.boundary n).ι (centeredForgetTip y) w := by
    constructor
    rw [← tip_fst, ← Category.assoc, sq.w, Category.assoc]
  have hw : w ≫ twistedArrowTarget _ = SSet.const (SSet.opObjEquiv.symm y) :=
    (homFiberAtVertexEquiv _ _ v).property
  obtain ⟨z, hz, hb⟩ := (twistedData b w sw hw).filler
  refine ⟨⟨⟨SSet.yonedaEquiv.symm z, hb, ?_⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, tip_fst]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hz
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end

end LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary
