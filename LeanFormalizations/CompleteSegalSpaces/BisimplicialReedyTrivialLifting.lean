module

public import LeanFormalizations.CompleteSegalSpaces.BisimplicialSkeletalAttachments
public import LeanFormalizations.CompleteSegalSpaces.RelativeReedyFibrations
public import LeanFormalizations.CompleteSegalSpaces.ReedyExternalProductLifting
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Trivial Reedy lifting against bisimplicial monomorphisms

Every bisimplicial monomorphism is a relative cell complex for exterior
simplex boundaries. Its actual total-degree successors are the relative
attachments, and its colimit exhausts the target. The exterior boundaries
give the pushout-product tests of the relative matching maps. Consequently
a map is a trivial Reedy fibration exactly when it lifts against all
bisimplicial monomorphisms.

The Reedy and exterior representable constructions are described in
Riehl–Verity, *Elements of ∞-Category Theory*, Appendices C and E.
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u
namespace LeanFormalizations.CompleteSegalSpaces

/-- Every bisimplex occurs in the relative filtration. -/
theorem iSup_relativeBisimplicialSkeletalStage {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) :
    (⨆ k, relativeBisimplicialSkeletalStage A k) = ⊤ := by
  apply top_unique
  intro j x _
  rw [Subfunctor.iSup_obj, Set.mem_iUnion]
  let k := biSimplexDegree (m := j.1.unop.len) (n := j.2.unop.len) x
  refine ⟨k + 1, Or.inr ?_⟩
  change k < k + 1
  exact Nat.lt_succ_self k

/-- The sequence of relative skeletal subpresheaves with their actual inclusions. -/
noncomputable def relativeBisimplicialSkeletalDiagram {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) :
    ℕ ⥤ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u) where
  obj k := (relativeBisimplicialSkeletalStage A k).toFunctor
  map f := Subfunctor.homOfLe (relativeBisimplicialSkeletalStage_mono A (leOfHom f))

/-- The inclusions of all relative stages into the ambient presheaf. -/
noncomputable def relativeBisimplicialSkeletalCocone {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) :
    Cocone (relativeBisimplicialSkeletalDiagram A) where
  pt := Functor.uncurry.obj X
  ι.app k := (relativeBisimplicialSkeletalStage A k).ι

set_option backward.isDefEq.respectTransparency false in
/-- The relative stages exhaust the ambient presheaf as a categorical colimit. -/
noncomputable def isColimit_relativeBisimplicialSkeletalCocone {X : BisimplicialSet.{u}}
    (A : Subfunctor (Functor.uncurry.obj X)) :
    IsColimit (relativeBisimplicialSkeletalCocone A) := by
  apply evaluationJointlyReflectsColimits
  intro j
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    have hx : x ∈ (⨆ k, relativeBisimplicialSkeletalStage A k).obj j := by
      rw [iSup_relativeBisimplicialSkeletalStage]
      exact Set.mem_univ _
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    exact ⟨k, ⟨x, hk⟩, rfl⟩
  · intro k x y h
    exact ⟨k, 𝟙 k, congrArg _ (Subtype.ext h)⟩

/-- The exterior cell boundary inclusion indexed by the two simplex degrees. -/
abbrev exteriorStdBoundaryInclusion (d : ℕ × ℕ) :
    (exteriorStdBoundary.{u} d.1 d.2).toFunctor ⟶ exteriorStdPresheaf d.1 d.2 :=
  (exteriorStdBoundary d.1 d.2).ι

set_option backward.isDefEq.respectTransparency false in
/-- An uncurried bisimplicial monomorphism is a relative exterior cell complex. -/
noncomputable def relativeBisimplicialCellComplexOfMono
    {X Y : BisimplicialSet.{u}} (i : X ⟶ Y) [Mono i] :
    RelativeCellComplex.{u}
      (basicCell := fun (_ : ℕ) ↦ exteriorStdBoundaryInclusion.{u})
      (Functor.uncurry.map i) := by
  let A := Subfunctor.range (Functor.uncurry.map i)
  haveI : Mono (Functor.uncurry.map i) := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro j
    exact (NatTrans.mono_iff_mono_app _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance j.1) j.2
  refine
    { F := relativeBisimplicialSkeletalDiagram A
      isoBot := ?_
      incl := (relativeBisimplicialSkeletalCocone A).ι
      isColimit := isColimit_relativeBisimplicialSkeletalCocone A
      fac := ?_
      attachCells := ?_ }
  · exact eqToIso (congrArg Subfunctor.toFunctor (relativeBisimplicialSkeletalStage_zero A)) ≪≫
      (asIso (Subfunctor.toRange (Functor.uncurry.map i))).symm
  · change (eqToIso _ ≪≫ (asIso (Subfunctor.toRange (Functor.uncurry.map i))).symm).inv ≫
        (relativeBisimplicialSkeletalStage A 0).ι = Functor.uncurry.map i
    have transport {B C : Subfunctor (Functor.uncurry.obj Y)} (h : B = C) :
        (eqToIso (congrArg Subfunctor.toFunctor h)).inv ≫ B.ι = C.ι := by
      subst C
      simp
    rw [Iso.trans_inv, Category.assoc, transport (relativeBisimplicialSkeletalStage_zero A)]
    exact Subfunctor.toRange_ι _
  · intro k _
    refine
      { ι := RelativeBisimplicialCell A k
        π c := (c.horizontalDegree, c.verticalDegree)
        cofan₁ := relativeBisimplicialCellBoundaryCofan A k
        cofan₂ := relativeBisimplicialCellCofan A k
        isColimit₁ := relativeBisimplicialCellBoundaryCofan_isColimit A k
        isColimit₂ := relativeBisimplicialCellCofan_isColimit A k
        m := (relativeBisimplicialCellBoundary A k).ι
        hm c := by rfl
        g₁ := relativeBisimplicialCellAttach A k
        g₂ := relativeBisimplicialCellSumToNext A k
        isPushout := isPushout_relativeBisimplicialSkeletalStage A k }

/-- Lifting against every exterior boundary gives lifts against all bisimplicial monomorphisms. -/
theorem hasLiftingProperty_of_exteriorStdBoundary
    {X Y A B : BisimplicialSet.{u}} (i : A ⟶ B) [Mono i] (f : X ⟶ Y)
    (h : ∀ d, HasLiftingProperty (exteriorStdBoundaryInclusion d) (Functor.uncurry.map f)) :
    HasLiftingProperty i f := by
  let I := MorphismProperty.ofHoms exteriorStdBoundaryInclusion.{u}
  have hf : I.rlp (Functor.uncurry.map f) := by
    rintro _ _ _ ⟨d⟩
    exact h d
  have hf' := transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{u} I ℕ
    (Functor.uncurry.map i)
    ⟨(relativeBisimplicialCellComplexOfMono i).transfiniteCompositionOfShape
      exteriorStdBoundaryInclusion.{u}⟩ _ hf
  exact (Functor.hasLiftingProperty_iff_of_isEquivalence Functor.currying.functor i f).1 hf'

set_option backward.isDefEq.respectTransparency false in
private def exteriorBoundaryFromVerticalFace (m n : ℕ) :
    uncurry.obj ((simplicialSpaceExternalProduct.obj (Δ[m] : SSet.{u})).obj (SSet.boundary n).toSSet) ⟶
      (exteriorStdBoundary m n).toFunctor where
  app _ := ↾fun x ↦ ⟨(x.1, x.2.1), Or.inr x.2.2⟩
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private def exteriorBoundaryFromHorizontalFace (m n : ℕ) :
    uncurry.obj ((simplicialSpaceExternalProduct.obj (SSet.boundary m).toSSet).obj (Δ[n] : SSet.{u})) ⟶
      (exteriorStdBoundary m n).toFunctor where
  app _ := ↾fun x ↦ ⟨(x.1.1, x.2), Or.inl x.1.2⟩
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isPushout_exteriorStdBoundary (m n : ℕ) :
    IsPushout
      (uncurry.map ((simplicialSpaceExternalProduct.map (SSet.boundary.{u} m).ι).app
        (SSet.boundary.{u} n).toSSet))
      (uncurry.map ((simplicialSpaceExternalProduct.obj (SSet.boundary.{u} m).toSSet).map
        (SSet.boundary.{u} n).ι))
      (exteriorBoundaryFromVerticalFace m n)
      (exteriorBoundaryFromHorizontalFace m n) := by
  apply IsPushout.of_forall_isPushout_app
  intro j
  have : Mono ((exteriorBoundaryFromVerticalFace m n).app j) := by
    rw [mono_iff_injective]
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    have he := congrArg Subtype.val h
    change (a, b.val) = (c, d.val) at he
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    exact Prod.ext ha (Subtype.ext hb)
  apply Types.isPushout_of_isPullback_of_mono'
  · apply (Types.isPullback_iff _ _ _ _).2
    refine ⟨rfl, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h₁, h₂⟩
      change (a.val, b) = (c.val, d) at h₁
      change (a, b.val) = (c, d.val) at h₂
      have ha := congrArg Prod.fst h₂
      have hb := congrArg Prod.snd h₁
      exact Prod.ext ha hb
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      have he := congrArg Subtype.val h
      change (a, b.val) = (c.val, d) at he
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      exact ⟨(c, b), Prod.ext ha.symm rfl, Prod.ext rfl hb⟩
  · apply Set.eq_univ_of_forall
    rintro ⟨⟨a, b⟩, h | h⟩
    · exact Or.inr ⟨(⟨a, h⟩, b), rfl⟩
    · exact Or.inl ⟨(a, ⟨b, h⟩), rfl⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ _ _ h
    have he := congrArg Subtype.val h
    change (a.val, b) = (c.val, d) at he
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    exact Prod.ext (Subtype.ext ha) hb

/-- The exterior pushout product of two simplex boundary inclusions. -/
noncomputable abbrev exteriorBoundaryPushoutProduct (m n : ℕ) :=
  Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
    (SSet.boundary.{u} m).ι (SSet.boundary.{u} n).ι

set_option backward.isDefEq.respectTransparency false in
/-- The actual exterior boundary inclusion presents the uncurried Leibniz map. -/
@[no_expose]
noncomputable def exteriorBoundaryPushoutProductArrowIso (m n : ℕ) :
    Arrow.mk (uncurry.map (exteriorBoundaryPushoutProduct.{u} m n).ι) ≅
      Arrow.mk (exteriorStdBoundary.{u} m n).ι := by
  let F : BisimplicialSet.{u} ≌ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u) :=
    Functor.currying
  let P := exteriorBoundaryPushoutProduct.{u} m n
  let h := P.isPushout.map F.functor
  let e := h.isoIsPushout _ _ (isPushout_exteriorStdBoundary.{u} m n)
  refine Arrow.isoMk e (Iso.refl _) ?_
  change e.hom ≫ (exteriorStdBoundary m n).ι = F.functor.map P.ι ≫ 𝟙 _
  rw [Category.comp_id]
  symm
  apply h.hom_ext
  · rw [← F.functor.map_comp, P.inl_ι, ← Category.assoc, IsPushout.inl_isoIsPushout_hom]
    rfl
  · rw [← F.functor.map_comp, P.inr_ι, ← Category.assoc, IsPushout.inr_isoIsPushout_hom]
    rfl

private theorem hasLiftingProperty_exteriorStdBoundary_iff {X Y : BisimplicialSet.{u}}
    (f : X ⟶ Y) (m n : ℕ) :
    HasLiftingProperty (exteriorStdBoundary.{u} m n).ι (uncurry.map f) ↔
      HasLiftingProperty (exteriorBoundaryPushoutProduct.{u} m n).ι f := by
  rw [← Functor.hasLiftingProperty_iff_of_isEquivalence Functor.currying.functor]
  simp only [← llp_ofHoms_iff_hasLiftingProperty Unit]
  exact (MorphismProperty.arrow_mk_iso_iff _ (exteriorBoundaryPushoutProductArrowIso m n)).symm

private theorem mono_exteriorBoundaryPushoutProduct (m n : ℕ) :
    Mono (exteriorBoundaryPushoutProduct.{u} m n).ι := by
  apply Functor.uncurry.mono_of_mono_map
  exact ((monomorphisms (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type u)).arrow_mk_iso_iff
    (exteriorBoundaryPushoutProductArrowIso m n)).2 inferInstance

/-- The trivial Reedy fibrations are the maps lifting against all bisimplicial monomorphisms. -/
theorem isReedyTrivialFibration_iff_rlp_monomorphisms
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    IsReedyTrivialFibration f ↔ (monomorphisms BisimplicialSet.{u}).rlp f := by
  constructor
  · intro hf A B i hi
    let : Mono i := hi
    apply hasLiftingProperty_of_exteriorStdBoundary i f
    rintro ⟨m, n⟩
    apply (hasLiftingProperty_exteriorStdBoundary_iff f m n).2
    apply (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct
      (SSet.boundary m).ι (SSet.boundary n).ι f).1
    exact (isReedyTrivialFibration_iff_relativeHorizontalRestriction_mono f).1 hf
      (SSet.boundary m).ι _ inferInstance
  · intro hf m
    apply ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
      (relativeHorizontalRestrictionBoundaryArrowIso f m)).1
    rw [SSet.rlp_monomorphisms]
    rintro A B _ ⟨n⟩
    exact (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct
      (SSet.boundary m).ι (SSet.boundary n).ι f).2
      (hf _ (mono_exteriorBoundaryPushoutProduct m n))

-- The coherent nerve of this projection has nonterminal base. Its actual
-- lifting tests include a proper (1,2)-boundary and the empty source in
-- degree zero.
set_option backward.isDefEq.respectTransparency false in
example :
    let B := (Δ[2] : SSet.{0})
    let A := SSet.coherentIso.{0} ⨯ B
    let p : A ⟶ B := prod.snd
    let f := coherentNerve.map p
    let F := (Functor.currying :
      BisimplicialSet.{0} ≌ (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Type)).inverse
    let C := exteriorStdBoundary.{0} 1 2
    let D := (⊥ : Subfunctor (exteriorStdPresheaf.{0} 0 0))
    let z := (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌),
      SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋2⦌))
    z ∉ C.obj (op ⦋1⦌, op ⦋2⦌) ∧
      Nonempty (C.toFunctor.obj (op ⦋0⦌, op ⦋2⦌)) ∧
      IsEmpty (D.toFunctor.obj (op ⦋0⦌, op ⦋0⦌)) ∧
      HasLiftingProperty (F.map C.ι) f ∧ HasLiftingProperty (F.map D.ι) f := by
  intro B A p f F C D z
  have hp : (monomorphisms SSet).rlp p :=
    (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      SSet.coherentIso.rlp_terminal_from
  have hf := (isReedyTrivialFibration_iff_rlp_monomorphisms f).1
    (coherentNerve_isReedyTrivialFibration_of_rlp_monomorphisms hp)
  refine ⟨?_, ?_, ⟨fun x ↦ x.property⟩, hf _ ?_, hf _ ?_⟩
  · intro h
    rcases h with h | h
    · obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 h
      exact hj ⟨j, rfl⟩
    · obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range _).1 h
      exact hj ⟨j, rfl⟩
  · let a := SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ (n := 0) 0)
    refine ⟨⟨(a, z.2), Or.inl ?_⟩⟩
    exact (SSet.mem_boundary_iff_notMem_range _).2
      ⟨0, fun ⟨j, hj⟩ ↦ Fin.succ_ne_zero j hj⟩
  · change Mono (Functor.currying.inverse.map C.ι)
    infer_instance
  · change Mono (Functor.currying.inverse.map D.ι)
    infer_instance

end LeanFormalizations.CompleteSegalSpaces
