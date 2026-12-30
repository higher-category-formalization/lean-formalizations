module

public import LeanFormalizations.Quasicategories.CylinderMappingFiber
public import LeanFormalizations.Quasicategories.InvertibleDiagramFullness
public import LeanFormalizations.Quasicategories.IsofibrationTargetLifting

/-!
# Relative endpoint evaluation on invertible arrows

Cisinski 3.5.8.1 uses evaluation at vertex one on the actual invertible-arrow
subcomplex. The relative comparison has endpoint evaluation and postcomposition
as its two projections. Its degree-zero lifting test is exactly the problem of
lifting an equivalence arrow with its terminal vertex prescribed.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem internalHomTranspose_postcomp {A B X Y : SSet.{u}}
    (f : A ⟶ (ihom B).obj X) (p : X ⟶ Y) :
    internalHomTranspose (f ≫ (ihom B).map p) =
      internalHomTranspose f ≫ (ihom A).map p := by
  simp only [internalHomTranspose, uncurry_natural_right, ← curry_natural_right, Category.assoc]

/-- Actual postcomposition on the simplicial subcomplex of invertible diagrams. -/
noncomputable def invertibleDiagramIhomMap (B : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) :
    (invertibleDiagramIhom B X : SSet.{u}) ⟶ (invertibleDiagramIhom B Y : SSet.{u}) :=
  Subcomplex.lift ((invertibleDiagramIhom B X).ι ≫ (ihom B).map p) (by
    rintro n _ ⟨⟨σ, hσ⟩, rfl⟩
    obtain ⟨g, hg⟩ := (mem_invertibleDiagramIhom_iff σ).mp hσ
    apply (mem_invertibleDiagramIhom_iff _).mpr
    refine ⟨g ≫ equivalenceCoreMap ((ihom (stdSimplex.obj n.unop)).map p), ?_⟩
    change _ = internalHomTranspose (SSet.yonedaEquiv.symm (((ihom B).map p).app n σ))
    rw [← SSet.yonedaEquiv_symm_comp, internalHomTranspose_postcomp, Category.assoc,
      equivalenceCoreMap_ι, ← Category.assoc, hg])

/-- Forgetting the invertibility condition gives ambient postcomposition. -/
@[reassoc (attr := simp)]
theorem invertibleDiagramIhomMap_ι (B : SSet.{u}) {X Y : SSet.{u}} (p : X ⟶ Y) :
    invertibleDiagramIhomMap B p ≫ (invertibleDiagramIhom B Y).ι =
      (invertibleDiagramIhom B X).ι ≫ (ihom B).map p := by
  unfold invertibleDiagramIhomMap
  rfl

/-- The actual simplicial subcomplex of invertible arrows. -/
noncomputable abbrev invertibleArrowSpace (X : SSet.{u}) : SSet.{u} :=
  invertibleDiagramIhom (Δ[1] : SSet.{u}) X

/-- Evaluation at the terminal vertex `1` of the actual invertible-arrow subcomplex. -/
noncomputable def invertibleArrowTarget (X : SSet.{u}) : invertibleArrowSpace X ⟶ X :=
  (invertibleDiagramIhom (Δ[1] : SSet.{u}) X).ι ≫ arrowEndpoint X 1

/-- The actual comparison map of Cisinski (3.5.8.1). -/
noncomputable def relativeInvertibleArrowTarget {X Y : SSet.{u}} (p : X ⟶ Y) :
    invertibleArrowSpace X ⟶ pullback p (invertibleArrowTarget Y) :=
  pullback.lift (invertibleArrowTarget X) (invertibleDiagramIhomMap Δ[1] p) (by
    simp only [invertibleArrowTarget, invertibleDiagramIhomMap_ι_assoc, Category.assoc,
      arrowEndpoint_postcomp])

/-- The first projection is actual terminal endpoint evaluation. -/
@[reassoc (attr := simp)]
theorem relativeInvertibleArrowTarget_fst {X Y : SSet.{u}} (p : X ⟶ Y) :
    relativeInvertibleArrowTarget p ≫ pullback.fst p (invertibleArrowTarget Y) =
      invertibleArrowTarget X :=
  pullback.lift_fst _ _ _

/-- The second projection is actual postcomposition. -/
@[reassoc (attr := simp)]
theorem relativeInvertibleArrowTarget_snd {X Y : SSet.{u}} (p : X ⟶ Y) :
    relativeInvertibleArrowTarget p ≫ pullback.snd p (invertibleArrowTarget Y) =
      invertibleDiagramIhomMap Δ[1] p :=
  pullback.lift_snd _ _ _

private theorem invertibleArrowVertex_iff {X : SSet.{u}} [X.Quasicategory]
    (e : (Δ[1] : SSet.{u}) ⟶ X) :
    functionSpaceVertexEquiv Δ[1] X e ∈ (invertibleDiagramIhom Δ[1] X).obj (op ⦋0⦌) ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  rw [functionSpaceVertexEquiv_mem_invertibleDiagramIhom_iff,
    ← range_le_equivalenceCore_iff_isIso_homMk, Subcomplex.range_eq_ofSimplex,
    Subcomplex.ofSimplex_le_iff, edge_mem_equivalenceCore_iff]

/-- The actual points of the invertible-arrow subcomplex correspond to arrows
equipped with the property of admitting inverse triangles. -/
noncomputable def invertibleArrowPointEquiv (X : SSet.{u}) [X.Quasicategory] :
    { e : (Δ[1] : SSet.{u}) ⟶ X // Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct } ≃
      ((Δ[0] : SSet.{u}) ⟶ invertibleArrowSpace X) :=
  ((functionSpaceVertexEquiv Δ[1] X).subtypeEquiv
    (fun e ↦ (invertibleArrowVertex_iff e).symm)).trans
      (SSet.yonedaEquiv (X := invertibleArrowSpace X) (n := ⦋0⦌)).symm

/-- The point of the arrow subcomplex forgets to the ordinary vertex of that arrow. -/
@[reassoc]
theorem invertibleArrowPointEquiv_ι {X : SSet.{u}} [X.Quasicategory]
    (e : { e : (Δ[1] : SSet.{u}) ⟶ X // Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct }) :
    invertibleArrowPointEquiv X e ≫ (invertibleDiagramIhom Δ[1] X).ι =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv Δ[1] X e.val) := by
  unfold invertibleArrowPointEquiv
  rw [Equiv.trans_apply, SSet.yonedaEquiv_symm_comp]
  rfl

/-- In the interval description, evaluation at vertex one is precomposition by
the face map `δ 0`. -/
@[reassoc]
theorem invertibleArrowPointEquiv_target {X : SSet.{u}} [X.Quasicategory]
    (e : { e : (Δ[1] : SSet.{u}) ⟶ X // Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct }) :
    invertibleArrowPointEquiv X e ≫ invertibleArrowTarget X =
      stdSimplex.δ (0 : Fin 2) ≫ e.val := by
  rw [invertibleArrowTarget, invertibleArrowPointEquiv_ι_assoc, functionSpaceVertexEquiv]
  simp only [Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom,
    Category.comp_id, Equiv.symm_apply_apply]
  rw [curry', ← curry_natural_left, curry_arrowEndpoint]
  simp only [CartesianMonoidalCategory.rightUnitor_hom,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc, leftCylinderEndpoint,
    CartesianMonoidalCategory.lift_fst_assoc, stdSimplex.δ_zero_eq_const]

private theorem invertibleArrowPointEquiv_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y)
    (e : { e : (Δ[1] : SSet.{u}) ⟶ X // Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct }) :
    invertibleArrowPointEquiv X e ≫ invertibleDiagramIhomMap Δ[1] p =
      invertibleArrowPointEquiv Y ⟨e.val ≫ p, by
        rw [SSet.yonedaEquiv_comp]
        obtain ⟨i⟩ := e.property
        exact ⟨(i.map p).ofEq rfl⟩⟩ := by
  apply (cancel_mono (invertibleDiagramIhom Δ[1] Y).ι).1
  rw [Category.assoc, invertibleDiagramIhomMap_ι, ← Category.assoc, invertibleArrowPointEquiv_ι,
    SSet.yonedaEquiv_symm_comp, functionSpaceVertexEquiv_post, invertibleArrowPointEquiv_ι]

private noncomputable def isInitial_boundary_zero : IsInitial (∂Δ[0] : SSet.{u}) := by
  rw [boundary_zero]
  exact Subcomplex.isInitialBot

/-- The two actual lifting problems in Cisinski (3.5.8.2) are equivalent. -/
theorem hasLiftingProperty_relativeInvertibleArrowTarget_zero_iff
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) :
    HasLiftingProperty (boundary 0).ι (relativeInvertibleArrowTarget p) ↔
      LiftsEquivalenceEdgesAt p 0 := by
  let hEmpty := isInitial_boundary_zero.{u}
  constructor
  · intro hp a e ha he
    let ep := invertibleArrowPointEquiv Y ⟨e, he⟩
    have hb : a ≫ p = ep ≫ invertibleArrowTarget Y :=
      ha.trans (invertibleArrowPointEquiv_target ⟨e, he⟩).symm
    let bottom := pullback.lift a ep hb
    let sq : CommSq (hEmpty.to (invertibleArrowSpace X)) (boundary 0).ι
        (relativeInvertibleArrowTarget p) bottom := ⟨hEmpty.hom_ext _ _⟩
    obtain ⟨l⟩ := (hp.sq_hasLift sq).exists_lift
    let d := (invertibleArrowPointEquiv X).symm l.l
    have hd : invertibleArrowPointEquiv X d = l.l := (invertibleArrowPointEquiv X).apply_symm_apply _
    refine ⟨d.val, ?_, ?_, d.property⟩
    · rw [← invertibleArrowPointEquiv_target d, hd, ← relativeInvertibleArrowTarget_fst p,
        ← Category.assoc, l.fac_right]
      exact pullback.lift_fst _ _ _
    · have hright : l.l ≫ invertibleDiagramIhomMap Δ[1] p = ep := by
        rw [← relativeInvertibleArrowTarget_snd p, ← Category.assoc, l.fac_right]
        exact pullback.lift_snd _ _ _
      rw [← hd, invertibleArrowPointEquiv_map] at hright
      exact congrArg Subtype.val ((invertibleArrowPointEquiv Y).injective hright)
  · intro hp
    constructor
    intro a b sq
    let x := b ≫ pullback.fst p (invertibleArrowTarget Y)
    let e := (invertibleArrowPointEquiv Y).symm (b ≫ pullback.snd p (invertibleArrowTarget Y))
    have he : invertibleArrowPointEquiv Y e = b ≫ pullback.snd p (invertibleArrowTarget Y) :=
      (invertibleArrowPointEquiv Y).apply_symm_apply _
    have hx : x ≫ p = stdSimplex.δ (0 : Fin 2) ≫ e.val := by
      change (b ≫ pullback.fst p (invertibleArrowTarget Y)) ≫ p = _
      rw [← invertibleArrowPointEquiv_target e, he, Category.assoc, pullback.condition,
        ← Category.assoc]
    obtain ⟨l, hl, hlp, hInv⟩ := hp x e.val hx e.property
    refine CommSq.HasLift.mk' ⟨invertibleArrowPointEquiv X ⟨l, hInv⟩, hEmpty.hom_ext _ _, ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, relativeInvertibleArrowTarget_fst, invertibleArrowPointEquiv_target]
      exact hl
    · rw [Category.assoc, relativeInvertibleArrowTarget_snd, invertibleArrowPointEquiv_map, ← he]
      exact congrArg (invertibleArrowPointEquiv Y) (Subtype.ext hlp)

private theorem hasLiftingProperty_boundary_zero_iff_surjective {X Y : SSet.{u}} (p : X ⟶ Y) :
    HasLiftingProperty (boundary 0).ι p ↔ Function.Surjective (p.app (op ⦋0⦌)) := by
  let hEmpty := isInitial_boundary_zero.{u}
  constructor
  · intro hp y
    let b : (Δ[0] : SSet.{u}) ⟶ Y := SSet.yonedaEquiv.symm y
    let sq : CommSq (hEmpty.to X) (boundary 0).ι p b := ⟨hEmpty.hom_ext _ _⟩
    obtain ⟨l⟩ := (hp.sq_hasLift sq).exists_lift
    refine ⟨SSet.yonedaEquiv l.l, ?_⟩
    rw [← SSet.yonedaEquiv_comp, l.fac_right]
    exact SSet.yonedaEquiv.apply_symm_apply y
  · intro hp
    constructor
    intro a b sq
    obtain ⟨x, hx⟩ := hp (SSet.yonedaEquiv b)
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm x, hEmpty.hom_ext _ _, ?_⟩
    apply SSet.yonedaEquiv.injective
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Surjectivity on the vertices of (3.5.8.1) is the terminal equivalence-edge lifting
criterion from (3.5.8.2). -/
theorem surjective_relativeInvertibleArrowTarget_iff
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) :
    Function.Surjective ((relativeInvertibleArrowTarget p).app (op ⦋0⦌)) ↔
      LiftsEquivalenceEdgesAt p 0 :=
  (hasLiftingProperty_boundary_zero_iff_surjective _).symm.trans
    (hasLiftingProperty_relativeInvertibleArrowTarget_zero_iff p)

/-- For an inner fibration between quasicategories, relative evaluation at
the terminal vertex lifts the zero boundary exactly when the inner fibration
is an isofibration (Cisinski 3.5.8). -/
theorem hasLiftingProperty_relativeInvertibleArrowTarget_zero_iff_quasicategoryIsofibrations
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y)
    [hInner : InnerFibration p] :
    HasLiftingProperty (boundary 0).ι (relativeInvertibleArrowTarget p) ↔
      quasicategoryIsofibrations p :=
  (hasLiftingProperty_relativeInvertibleArrowTarget_zero_iff p).trans
    ((and_iff_right hInner).symm.trans
      (quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdgesAtTarget p).symm)

end LeanFormalizations.Quasicategories
