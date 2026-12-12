module

public import LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredLifting
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Fixed-target twisted arrows and their strict fibers

Restrict the two boundary lifting properties to a prescribed source.
The section of the first restriction collapses the entire suffix. Its
composite with the other restriction is the original comparison.
-/

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet AugmentedSimplexCategory MorphismProperty

noncomputable section

variable {X : SSet.{u}}

namespace TwistedArrowCenteredBoundary

private abbrev proj (y : X _⦋0⦌) :=
  leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)

private abbrev source (y : X _⦋0⦌) := centeredForgetBlock y ≫ proj y

set_option backward.isDefEq.respectTransparency false in
private theorem source_eq (y : X _⦋0⦌) :
    source y = centeredForgetTip y ≫ twistedArrowSource X := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  change SSet.yonedaEquiv (simplicialJoinInl (stdSimplex.obj d.unop) Δ[0] ≫
    (simplicialJoinStdIso d.unop.len 0).hom ≫ SSet.yonedaEquiv.symm
      (X.map (includeSuffixPointOrdinal.app d.unop).op z.val)) =
    X.map (inl' d.unop d.unop).op (X.map (includeTwistedOrdinal.app d.unop).op z.val)
  erw [← Category.assoc, simplicialJoinStdIso_inl, ← SSet.yonedaEquiv_naturality,
    Equiv.apply_symm_apply]
  erw [map_ordinal_comp_apply (inl' d.unop ⦋0⦌) (includeSuffixPointOrdinal.app d.unop),
    map_ordinal_comp_apply (inl' d.unop d.unop) (includeTwistedOrdinal.app d.unop)]
  exact congrArg (fun f ↦ X.map f.op z.val)
    (inl_comp_tensorHomOf (inl' d.unop ⦋0⦌) (𝟙 d.unop)).symm

private abbrev atPoint {A : SSet.{u}} (p : A ⟶ X) (x : X _⦋0⦌) :=
  pullback.fst p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private theorem atPoint_comp {A : SSet.{u}} (p : A ⟶ X) (x : X _⦋0⦌) :
    atPoint p x ≫ p = SSet.const x := by
  rw [atPoint, pullback.condition, SSet.comp_const]

private abbrev center (x y : X _⦋0⦌) :=
  pullback (source y) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private def blockAt (x y : X _⦋0⦌) : center x y ⟶ rightMappingSpace x y :=
  pullback.lift (atPoint (source y) x ≫ centeredForgetBlock y) (pullback.snd _ _)
    (by rw [Category.assoc]; exact pullback.condition)

private def sectionAt (x y : X _⦋0⦌) : rightMappingSpace x y ⟶ center x y :=
  pullback.lift (atPoint (proj y) x ≫ centeredSection y) (pullback.snd _ _)
    (by erw [source, Category.assoc, ← Category.assoc (centeredSection y),
      centeredSection_forgetBlock, Category.id_comp]; exact pullback.condition)

private theorem blockAt_fst (x y : X _⦋0⦌) :
    blockAt x y ≫ atPoint (proj y) x = atPoint (source y) x ≫ centeredForgetBlock y :=
  pullback.lift_fst _ _ _

private theorem sectionAt_fst (x y : X _⦋0⦌) :
    sectionAt x y ≫ atPoint (source y) x = atPoint (proj y) x ≫ centeredSection y :=
  pullback.lift_fst _ _ _

private theorem sectionAt_blockAt (x y : X _⦋0⦌) :
    sectionAt x y ≫ blockAt x y = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ atPoint (proj y) x = _
    erw [Category.assoc, blockAt_fst, ← Category.assoc, sectionAt_fst,
      Category.assoc, centeredSection_forgetBlock, Category.comp_id]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem rlp_at {A B D : SSet.{u}} {p : A ⟶ X} {q : B ⟶ X} {x : X _⦋0⦌}
    {f : A ⟶ B} (hf : (monomorphisms SSet.{u}).rlp f) (hp : p = f ≫ q)
    (d : D ⟶ B) (hd : d ≫ q = SSet.const x)
    (g : pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶ D)
    (hg : g ≫ d = atPoint p x ≫ f)
    (he : ∀ {T : SSet.{u}} (a b : T ⟶ D), a ≫ d = b ≫ d → a = b) :
    (monomorphisms SSet.{u}).rlp g := by
  intro U V i hi
  constructor
  intro a b sq
  have sq' : CommSq (a ≫ atPoint p x) i f (b ≫ d) := by
    constructor
    rw [Category.assoc, ← hg, ← Category.assoc, sq.w, Category.assoc]
  have := hf i hi
  have hl : sq'.lift ≫ p = SSet.const x := by
    refine (congrArg (sq'.lift ≫ ·) hp).trans ?_
    rw [← Category.assoc, sq'.fac_right, Category.assoc, hd, SSet.comp_const]
  let l := pullback.lift sq'.lift (stdSimplex.isTerminalObj₀.from V)
    (show sq'.lift ≫ p = _ by rw [hl, SSet.comp_const])
  have h : l ≫ atPoint p x = sq'.lift := pullback.lift_fst _ _ _
  refine ⟨⟨⟨l, ?_, he _ _ ?_⟩⟩⟩
  · apply pullback.hom_ext
    · change _ ≫ atPoint p x = _
      rw [Category.assoc, h, sq'.fac_left]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [Category.assoc, hg, ← Category.assoc, h, sq'.fac_right]

private theorem rlp_blockAt [X.Quasicategory] (x y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (blockAt x y) := by
  apply rlp_at (rlp_block y) (p := source y) rfl (atPoint (proj y) x)
    (atPoint_comp _ _) _ (blockAt_fst x y)
  exact fun _ _ h ↦ pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

end TwistedArrowCenteredBoundary

open TwistedArrowCenteredBoundary

public section

/-- Restrict the twisted-arrow projection along the specified target vertex. -/
@[expose] def twistedArrowAtTarget (y : X _⦋0⦌) : SSet.{u} :=
  pullback (twistedArrowTarget X)
    (SSet.const (SSet.opObjEquiv.symm y) : (Δ[0] : SSet.{u}) ⟶ X.op)

/-- The fixed-target comparison of HA Proposition 5.2.1.10. -/
def pointOvercategoryToTwistedArrowAtTarget (y : X _⦋0⦌) :
    leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) ⟶ twistedArrowAtTarget y :=
  (homFiberAtVertexEquiv (twistedArrowTarget X) (SSet.opObjEquiv.symm y)).symm
    ⟨pointOvercategoryToTwistedArrow y, pointOvercategoryToTwistedArrow_target y⟩

theorem pointOvercategoryToTwistedArrowAtTarget_fst (y : X _⦋0⦌) :
    pointOvercategoryToTwistedArrowAtTarget y ≫ pullback.fst _ _ =
      pointOvercategoryToTwistedArrow y :=
  pullback.lift_fst _ _ _

theorem pointOvercategoryToTwistedArrowAtTarget_source (y : X _⦋0⦌) :
    pointOvercategoryToTwistedArrowAtTarget y ≫ pullback.fst _ _ ≫ twistedArrowSource X =
      leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X) := by
  erw [← Category.assoc, pointOvercategoryToTwistedArrowAtTarget_fst,
    pointOvercategoryToTwistedArrow_source]

/-- The strict fiber of the twisted-arrow projection at the ordered pair. -/
@[expose] def twistedArrowFiber (x y : X _⦋0⦌) : SSet.{u} :=
  pullback (twistedArrowProjection X)
    (prod.lift (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) (SSet.const (SSet.opObjEquiv.symm y)))

/-- Retain the actual twisted-arrow simplex in the fiber. -/
def twistedArrowFiberInclusion (x y : X _⦋0⦌) : twistedArrowFiber x y ⟶ twistedArrow X :=
  pullback.fst _ _

end

namespace TwistedArrowCenteredBoundary

private theorem fiber_ext {A : SSet.{u}} {x y : X _⦋0⦌} {a b : A ⟶ twistedArrowFiber x y}
    (h : a ≫ twistedArrowFiberInclusion x y = b ≫ twistedArrowFiberInclusion x y) : a = b :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem endpoints (x y : X _⦋0⦌) :
    twistedArrowFiberInclusion x y ≫ twistedArrowSource X = SSet.const x ∧
    twistedArrowFiberInclusion x y ≫ twistedArrowTarget X = SSet.const (SSet.opObjEquiv.symm y) := by
  unfold twistedArrowFiberInclusion twistedArrowFiber
  constructor
  · rw [← twistedArrowProjection_fst, ← Category.assoc, pullback.condition,
      Category.assoc, prod.lift_fst, SSet.comp_const]
  · rw [← twistedArrowProjection_snd, ← Category.assoc, pullback.condition,
      Category.assoc, prod.lift_snd, SSet.comp_const]

private def fiberLift {A : SSet.{u}} (x y : X _⦋0⦌) (a : A ⟶ twistedArrow X)
    (hs : a ≫ twistedArrowSource X = SSet.const x)
    (ht : a ≫ twistedArrowTarget X = SSet.const (SSet.opObjEquiv.symm y)) :
    A ⟶ twistedArrowFiber x y :=
  pullback.lift a (stdSimplex.isTerminalObj₀.from A) (by
    apply prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, hs, Category.assoc, prod.lift_fst,
        SSet.comp_const]
    · rw [Category.assoc, twistedArrowProjection_snd, ht, Category.assoc, prod.lift_snd,
        SSet.comp_const])

private def tipAt (x y : X _⦋0⦌) : center x y ⟶ twistedArrowFiber x y :=
  fiberLift x y (atPoint (source y) x ≫ centeredForgetTip y)
    (by rw [Category.assoc, ← source_eq, atPoint_comp])
    (by rw [Category.assoc, centeredForgetTip_target, SSet.comp_const])

private theorem tipAt_inclusion (x y : X _⦋0⦌) :
    tipAt x y ≫ twistedArrowFiberInclusion x y = atPoint (source y) x ≫ centeredForgetTip y :=
  pullback.lift_fst _ _ _

private theorem rlp_tipAt [X.Quasicategory] (x y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (tipAt x y) := by
  let d : twistedArrowFiber x y ⟶ targetFiber y :=
    (homFiberAtVertexEquiv (twistedArrowTarget X) (SSet.opObjEquiv.symm y)).symm
      ⟨twistedArrowFiberInclusion x y, (endpoints x y).2⟩
  let j := pullback.fst (twistedArrowTarget X) (targetConst y)
  have hd : d ≫ j = twistedArrowFiberInclusion x y := pullback.lift_fst _ _ _
  have ht : tip y ≫ j = centeredForgetTip y := tip_fst y
  apply rlp_at (rlp_tip y) (p := source y) (q := j ≫ twistedArrowSource X)
    (by rw [← Category.assoc, ht, source_eq]) d
    (by rw [← Category.assoc, hd, (endpoints x y).1])
  · apply pullback.hom_ext
    · change _ ≫ j = _ ≫ j
      rw [Category.assoc, hd, tipAt_inclusion, Category.assoc, ht]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro T a b h
    apply fiber_ext
    rw [← hd, ← Category.assoc, ← Category.assoc, h]

end TwistedArrowCenteredBoundary

private theorem inverse_of_span {A B C : SSet.{u}}
    {p : C ⟶ A} {q : C ⟶ B}
    (hp : (monomorphisms SSet.{u}).rlp p) (hq : (monomorphisms SSet.{u}).rlp q)
    (s : A ⟶ C) (hs : s ≫ p = 𝟙 A) :
    HasSimplicialHomotopyInverse (s ≫ q) := by
  obtain ⟨t, _, ht, _⟩ := exists_coherentSection_of_rlp_monomorphisms hq
  refine ⟨t ≫ p, ?_, ?_⟩
  · obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hq
      (show ((s ≫ q) ≫ t) ≫ q = s ≫ q by rw [Category.assoc, ht, Category.comp_id]) rfl
    exact ⟨homotopyOfCoherentCylinder (H ≫ p)
      (by rw [← Category.assoc, h₀, Category.assoc]) (by rw [← Category.assoc, h₁, hs])⟩
  · obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hp
      (show ((t ≫ p) ≫ s) ≫ p = t ≫ p by rw [Category.assoc, hs, Category.comp_id]) rfl
    exact ⟨homotopyOfCoherentCylinder (H ≫ q)
      (by rw [← Category.assoc, h₀, Category.assoc]) (by rw [← Category.assoc, h₁, ht])⟩

public section

/-- The fixed-target comparison on the strict fiber over the source. -/
def rightMappingSpaceToTwistedArrowFiber (x y : X _⦋0⦌) :
    rightMappingSpace x y ⟶ twistedArrowFiber x y :=
  fiberLift x y (atPoint (proj y) x ≫ pointOvercategoryToTwistedArrow y)
    (by erw [Category.assoc, pointOvercategoryToTwistedArrow_source]; exact atPoint_comp _ _)
    (by erw [Category.assoc, pointOvercategoryToTwistedArrow_target, SSet.comp_const])

theorem rightMappingSpaceToTwistedArrowFiber_inclusion (x y : X _⦋0⦌) :
    rightMappingSpaceToTwistedArrowFiber x y ≫ twistedArrowFiberInclusion x y =
      pullback.fst (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ pointOvercategoryToTwistedArrow y :=
  pullback.lift_fst _ _ _

/-- HA Propositions 5.2.1.10–11, fiber comparison. Both homotopies are
ordinary simplicial homotopies, with no replacement of the strict fiber. -/
theorem hasSimplicialHomotopyInverse_rightMappingSpaceToTwistedArrowFiber
    [X.Quasicategory] (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (rightMappingSpaceToTwistedArrowFiber x y) := by
  have h : rightMappingSpaceToTwistedArrowFiber x y = sectionAt x y ≫ tipAt x y := by
    apply fiber_ext
    erw [rightMappingSpaceToTwistedArrowFiber_inclusion, Category.assoc, tipAt_inclusion,
      ← Category.assoc, sectionAt_fst, Category.assoc, centeredSection_forgetTip]
    rfl
  rw [h]
  exact inverse_of_span (rlp_blockAt x y) (rlp_tipAt x y) _ (sectionAt_blockAt x y)

end

set_option backward.isDefEq.respectTransparency false in
private theorem free_point (x y : X _⦋0⦌) (v : (rightMappingSpace x y) _⦋0⦌) :
    ((atPoint (proj y) x).app (op ⦋0⦌) v).right =
      (rightMappingSpaceHomEquiv Δ[0] x y (SSet.yonedaEquiv.symm v)).val := by
  let K : SSet.{u} := Δ[0]
  let p : Under K := Under.mk (SSet.const y)
  let e := (simplicialJoinUnderRightAdjunction K).homEquiv K p
  let g : K ⟶ (leftJoinExtensionsArrow K ⋙ Arrow.leftFunc).obj p :=
    SSet.yonedaEquiv.symm v ≫ atPoint (proj y) x
  let a := e.symm g
  have he := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 K))
  rw [show e a = g from e.apply_symm_apply g, ← SSet.yonedaEquiv_comp,
    Category.id_comp, Equiv.symm_apply_apply] at he
  change (SSet.yonedaEquiv g).right =
    simplicialJoinBifunctor.map (𝟙 (K, K)) ≫ a.right at he
  rw [simplicialJoinBifunctor.map_id, Category.id_comp] at he
  have h : SSet.yonedaEquiv g = (atPoint (proj y) x).app (op ⦋0⦌) v := by
    dsimp only [g]
    erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  rw [h] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- Under the usual edge description, the comparison retains the edge itself. -/
public theorem rightMappingSpaceToTwistedArrowFiber_vertex (x y : X _⦋0⦌)
    (v : (rightMappingSpace x y) _⦋0⦌) :
    (twistedArrowFiberInclusion x y).app (op ⦋0⦌)
      ((rightMappingSpaceToTwistedArrowFiber x y).app (op ⦋0⦌) v) =
        (rightMappingSpaceVertexEquiv x y v).edge := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (rightMappingSpaceToTwistedArrowFiber_inclusion x y) (op ⦋0⦌)) v
  refine h.trans ?_
  change SSet.yonedaEquiv (X := X) (n := ⦋1⦌)
    (stdSimplex.map (collapseTwistedOrdinal.app ⦋0⦌) ≫
      (simplicialJoinStdIso 0 0).inv ≫ ((atPoint (proj y) x).app (op ⦋0⦌) v).right) = _
  have hid : collapseTwistedOrdinal.app ⦋0⦌ = 𝟙 ⦋1⦌ := by decide
  erw [hid, stdSimplex.map_id, Category.id_comp, free_point, rightMappingSpaceHomEquiv_vertex_val,
    Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]

end

end LeanFormalizations.Quasicategories
