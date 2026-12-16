module

public import LeanFormalizations.Quasicategories.KappaRightExact
public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison

import LeanFormalizations.Quasicategories.KappaRightExactPointTest
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration

/-!
# Right exactness on undercategories

[HTT Lemma 5.3.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=410)
uses the point-overcategory criterion for a functor on undercategories.
A diagram in the point test over a cocone with apex `b` gives a diagram
in the point test over `b` by joining to the original indexing shape.
Extend the joined diagram and reassociate to get the required cocone.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

private theorem leftTranspose_restrict {K T T' D : SSet.{u}} (p : K ⟶ D)
    (i : T ⟶ T') (r : T' ⟶ joinExtensions p) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ i) ≫
        (((simplicialJoinUnderLeftAdjunction K).homEquiv T' (Under.mk p)).symm r).right =
      (((simplicialJoinUnderLeftAdjunction K).homEquiv T (Under.mk p)).symm (i ≫ r)).right := by
  exact congrArg Under.Hom.right
    ((simplicialJoinUnderLeftAdjunction K).homEquiv_naturality_left_symm
      (Y := Under.mk p) i r).symm

private theorem pullback_comp_condition {X Y Z U : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (d : U ⟶ pullback f g) :
    (d ≫ pullback.fst f g) ≫ f = (d ≫ pullback.snd f g) ≫ g := by
  simp only [Category.assoc, pullback.condition (f := f) (g := g)]

/-- A `κ`-right exact functor induces a `κ`-right exact functor on the
undercategories of any `κ`-small diagram and its image (HTT Lemma 5.3.2.8). -/
theorem IsKappaRightExact.joinExtensionsPostcomp
    {C D K : SSet.{u}} {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : IsKappaRightExact f κ) (hK : IsKappaSmall K κ) (p : K ⟶ C) :
    IsKappaRightExact (joinExtensionsPostcomp p f) κ := by
  let _ := hf.sourceQuasicategory
  let _ := hf.targetQuasicategory
  let _ := quasicategory_joinExtensions p
  let _ := quasicategory_joinExtensions (p ≫ f)
  let g := Quasicategories.joinExtensionsPostcomp p f
  apply isKappaRightExact_of_pointOvercategoryPullback hf.isRegular g
  intro y
  let P : SSet.{u} := Δ[0]
  let r : P ⟶ joinExtensions (p ≫ f) := SSet.const y
  let q := leftJoinExtensionsProjection r
  let L := simplicialJoinUnderLeft K
  let adj := simplicialJoinUnderLeftAdjunction K
  let adjP := simplicialJoinUnderRightAdjunction P
  let β := (adj.homEquiv P (Under.mk (p ≫ f))).symm r
  let βMap : simplicialJoin K P ⟶ D := β.right
  let b : P ⟶ D := simplicialJoinInr K P ≫ βMap
  let z := SSet.yonedaEquiv b
  have hz : (SSet.const z : P ⟶ D) = b := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hAmbient := hf.pointOvercategoryPullback z
  rw [hz] at hAmbient
  let qB := leftJoinExtensionsProjection b
  let : SSet.InnerFibration (pullback.fst g q) :=
    ⟨rightFibrations_le_innerFibrations _
      (rightFibrations.pullback_fst g q (rightFibrations_leftJoinExtensionsProjection r))⟩
  change IsKappaFiltered (pullback g q) κ
  refine ⟨SSet.quasicategory_of_innerFibration (pullback.fst g q), hf.isRegular, ?_⟩
  intro T hT d
  -- Transpose the two projections and join the test shape to the source diagram.
  let a := (adj.homEquiv T (Under.mk p)).symm (d ≫ pullback.fst g q)
  let c := (adjP.homEquiv T (Under.mk r)).symm (d ≫ pullback.snd g q)
  let cMap : simplicialJoin T P ⟶ joinExtensions (p ≫ f) := c.right
  let H := (adj.homEquiv (simplicialJoin T P) (Under.mk (p ≫ f))).symm cMap
  let e := simplicialJoinAssociator K T P
  let HMap : simplicialJoin K (simplicialJoin T P) ⟶ D := H.right
  let h : simplicialJoin (simplicialJoin K T) P ⟶ D := e.hom ≫ HMap
  have hcLeft : simplicialJoinInl T P ≫ cMap = (d ≫ pullback.fst g q) ≫ g := by
    have hc := simplicialJoinUnderRight_homEquiv_projection c
    change adjP.homEquiv T (Under.mk r) c ≫ q = simplicialJoinInl T P ≫ cMap at hc
    rw [(adjP.homEquiv T (Under.mk r)).apply_symm_apply] at hc
    exact hc.symm.trans (pullback_comp_condition g q d).symm
  have hhLeft : simplicialJoinInl (simplicialJoin K T) P ≫ h = a.right ≫ f := by
    change _ ≫ ((simplicialJoinAssociator K T P).hom ≫ HMap) = _
    rw [← Category.assoc, simplicialJoinInl_comp_associator]
    calc
      _ = ((adj.homEquiv T (Under.mk (p ≫ f))).symm
          (simplicialJoinInl T P ≫ cMap)).right := leftTranspose_restrict _ _ _
      _ = a.right ≫ f := by
        have ha := joinExtensionsPostcomp_homEquiv p f a
        rw [(adj.homEquiv T (Under.mk p)).apply_symm_apply] at ha
        change (d ≫ pullback.fst g q) ≫ g = _ at ha
        let trans := (adj.homEquiv T (Under.mk (p ≫ f))).symm
        have heq := congrArg trans (hcLeft.trans ha)
        exact congrArg Under.Hom.right (heq.trans (Equiv.symm_apply_apply _ _))
  have hhRight : simplicialJoinInr (simplicialJoin K T) P ≫ h = b := by
    have hKP : simplicialJoinBifunctor.map (simplicialJoinInl K T ×ₘ 𝟙 P) ≫ h = βMap := by
      change _ ≫ ((simplicialJoinAssociator K T P).hom ≫ HMap) = _
      rw [← Category.assoc, simplicialJoinMapInl_comp_associator]
      have hr : simplicialJoinInr T P ≫ cMap = r := Under.w c
      have hr' := congrArg (adj.homEquiv P (Under.mk (p ≫ f))).symm hr
      exact (leftTranspose_restrict (p ≫ f) (simplicialJoinInr T P) cMap).trans
        (congrArg Under.Hom.right hr')
    change simplicialJoinInr (simplicialJoin K T) P ≫ h = simplicialJoinInr K P ≫ βMap
    have hn : simplicialJoinInr K P ≫
        simplicialJoinBifunctor.map (simplicialJoinInl K T ×ₘ 𝟙 P) =
        simplicialJoinInr (simplicialJoin K T) P := by
      simpa only [Category.id_comp] using simplicialJoinInr_naturality (simplicialJoinInl K T) (𝟙 P)
    calc
      _ = (simplicialJoinInr K P ≫
          simplicialJoinBifunctor.map (simplicialJoinInl K T ×ₘ 𝟙 P)) ≫ h :=
        congrArg (fun m ↦ m ≫ h) hn.symm
      _ = _ := by rw [Category.assoc, hKP]
  let hUnder : (simplicialJoinUnderRight P).obj (simplicialJoin K T) ⟶ Under.mk b :=
    Under.homMk h hhRight
  let w : simplicialJoin K T ⟶ pullback f qB :=
    pullback.lift a.right (adjP.homEquiv (simplicialJoin K T) (Under.mk b) hUnder) (by
      exact hhLeft.symm.trans (simplicialJoinUnderRight_homEquiv_projection hUnder).symm)
  obtain ⟨wCone, hwCone⟩ := hAmbient.extend
    (IsKappaSmall.join hf.isRegular.aleph0_le hK hT) w
  -- After extending in the ambient point test, recover the two projections.
  let T' := simplicialJoin T P
  let i := simplicialJoinInl T P
  let j := simplicialJoinBifunctor.map (𝟙 K ×ₘ i)
  let w' : simplicialJoin K T' ⟶ pullback f qB := e.inv ≫ wCone
  have hw' : j ≫ w' = w := by
    change simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl T P) ≫
      ((simplicialJoinAssociator K T P).inv ≫ wCone) = w
    rw [← simplicialJoinInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc]
    exact hwCone
  let a' : simplicialJoin K T' ⟶ C := w' ≫ pullback.fst f qB
  have ha' : j ≫ a' = a.right := by
    change j ≫ (w' ≫ pullback.fst f qB) = _
    rw [← Category.assoc, hw']
    exact pullback.lift_fst _ _ _
  have ha'K : simplicialJoinInl K T' ≫ a' = p := by
    have hj : simplicialJoinInl K T ≫ j = simplicialJoinInl K T' := by
      simpa only [Category.id_comp] using simplicialJoinInl_naturality (𝟙 K) i
    rw [← hj, Category.assoc, ha']
    exact Under.w a
  let A : L.obj T' ⟶ Under.mk p := Under.homMk a' ha'K
  let aOut : T' ⟶ joinExtensions p := adj.homEquiv T' (Under.mk p) A
  have hA : i ≫ aOut = d ≫ pullback.fst g q := by
    change i ≫ adj.homEquiv T' (Under.mk p) A = _
    rw [← adj.homEquiv_naturality_left,
      show L.map i ≫ A = a from Under.UnderMorphism.ext ha']
    exact (adj.homEquiv T (Under.mk p)).apply_symm_apply _
  let h' := (adjP.homEquiv (simplicialJoin K T') (Under.mk b)).symm (w' ≫ pullback.snd f qB)
  let h'Map : simplicialJoin (simplicialJoin K T') P ⟶ D := h'.right
  have hh' : simplicialJoinBifunctor.map (j ×ₘ 𝟙 P) ≫ h'Map = h := by
    have heq : j ≫ (w' ≫ pullback.snd f qB) =
        adjP.homEquiv (simplicialJoin K T) (Under.mk b) hUnder := by
      rw [← Category.assoc, hw']
      exact pullback.lift_snd _ _ _
    have hn := adjP.homEquiv_naturality_left_symm (Y := Under.mk b) j (w' ≫ pullback.snd f qB)
    have heq' := congrArg (adjP.homEquiv (simplicialJoin K T) (Under.mk b)).symm heq
    exact congrArg Under.Hom.right (hn.symm.trans (heq'.trans (Equiv.symm_apply_apply _ _)))
  have hh'Left : simplicialJoinInl (simplicialJoin K T') P ≫ h'Map = a' ≫ f := by
    have hh'Proj := simplicialJoinUnderRight_homEquiv_projection h'
    change adjP.homEquiv (simplicialJoin K T') (Under.mk b) h' ≫ qB =
      simplicialJoinInl (simplicialJoin K T') P ≫ h'Map at hh'Proj
    rw [(adjP.homEquiv (simplicialJoin K T') (Under.mk b)).apply_symm_apply] at hh'Proj
    exact hh'Proj.symm.trans (pullback_comp_condition f qB w').symm
  let s : simplicialJoin K (simplicialJoin T' P) ⟶ D :=
    (simplicialJoinAssociator K T' P).inv ≫ h'Map
  have hsLeft : simplicialJoinBifunctor.map (𝟙 K ×ₘ simplicialJoinInl T' P) ≫ s = a' ≫ f := by
    change _ ≫ ((simplicialJoinAssociator K T' P).inv ≫ h'Map) = _
    rw [← simplicialJoinInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc, hh'Left]
  have hsK : simplicialJoinInl K (simplicialJoin T' P) ≫ s = p ≫ f := by
    have hn := simplicialJoinInl_naturality (𝟙 K) (simplicialJoinInl T' P)
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, hsLeft, ← Category.assoc, ha'K]
  let S : L.obj (simplicialJoin T' P) ⟶ Under.mk (p ≫ f) := Under.homMk s hsK
  let cOut : simplicialJoin T' P ⟶ joinExtensions (p ≫ f) :=
    adj.homEquiv (simplicialJoin T' P) (Under.mk (p ≫ f)) S
  have hcOutLeft : simplicialJoinInl T' P ≫ cOut = aOut ≫ g := by
    change simplicialJoinInl T' P ≫ adj.homEquiv _ _ S =
      adj.homEquiv _ _ A ≫ Quasicategories.joinExtensionsPostcomp p f
    rw [← adj.homEquiv_naturality_left, joinExtensionsPostcomp_homEquiv p f A]
    exact congrArg (adj.homEquiv T' (Under.mk (p ≫ f))) (Under.UnderMorphism.ext hsLeft)
  let jP := simplicialJoinBifunctor.map (i ×ₘ 𝟙 P)
  have hs : simplicialJoinBifunctor.map (𝟙 K ×ₘ jP) ≫ s = HMap := by
    have hn := simplicialJoinAssociator_naturality (𝟙 K) i (𝟙 P)
    change simplicialJoinBifunctor.map (j ×ₘ 𝟙 P) ≫
      (simplicialJoinAssociator K T' P).hom = e.hom ≫
        simplicialJoinBifunctor.map (𝟙 K ×ₘ jP) at hn
    apply (cancel_epi e.hom).1
    change e.hom ≫ (_ ≫ ((simplicialJoinAssociator K T' P).inv ≫ h'Map)) = e.hom ≫ HMap
    rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id_assoc, hh']
  have hcOut : jP ≫ cOut = c.right := by
    change jP ≫ adj.homEquiv (simplicialJoin T' P) (Under.mk (p ≫ f)) S = _
    rw [← adj.homEquiv_naturality_left,
      show L.map jP ≫ S = H from Under.UnderMorphism.ext hs]
    exact (adj.homEquiv (simplicialJoin T P) (Under.mk (p ≫ f))).apply_symm_apply cMap
  have hcOutRight : simplicialJoinInr T' P ≫ cOut = r := by
    have hn : simplicialJoinInr T P ≫ jP = simplicialJoinInr T' P := by
      simpa only [Category.id_comp] using simplicialJoinInr_naturality i (𝟙 P)
    rw [← hn, Category.assoc, hcOut]
    exact Under.w c
  let B : (simplicialJoinUnderRight P).obj T' ⟶ Under.mk r :=
    Under.homMk cOut hcOutRight
  let bOut : T' ⟶ leftJoinExtensions r := adjP.homEquiv T' (Under.mk r) B
  have hB : i ≫ bOut = d ≫ pullback.snd g q := by
    change i ≫ adjP.homEquiv T' (Under.mk r) B = _
    rw [← adjP.homEquiv_naturality_left,
      show (simplicialJoinUnderRight P).map i ≫ B = c from Under.UnderMorphism.ext hcOut]
    exact (adjP.homEquiv T (Under.mk r)).apply_symm_apply _
  let out : T' ⟶ pullback g q := pullback.lift aOut bOut
    (hcOutLeft.symm.trans (simplicialJoinUnderRight_homEquiv_projection B).symm)
  refine ⟨out, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, show out ≫ pullback.fst g q = aOut from pullback.lift_fst _ _ _]
    exact hA
  · rw [Category.assoc, show out ≫ pullback.snd g q = bOut from pullback.lift_snd _ _ _]
    exact hB

end LeanFormalizations.Quasicategories
