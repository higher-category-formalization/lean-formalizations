module

public import LeanFormalizations.Quasicategories.CartesianFibrations
public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.InitialObjects

import LeanFormalizations.Quasicategories.CartesianFibrationAmbientChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
import LeanFormalizations.Quasicategories.RightExactInitialVertices
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Initial fibers of filtered Cartesian fibrations

In [HTT Lemma 5.3.2.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=410)
the fiber over an initial object of a Cartesian fibration with filtered total
space is claimed to be a contractible Kan complex. We show that the actual
fiber is filtered, giving the weak contractibility invoked in Lurie’s proof
via HTT Lemma 5.3.1.20. The walking-arrow projection to a point supplies a
non-Kan fiber. The stronger Kan conclusion for right fibrations is proved in
`FilteredRightFibrationInitialFiber`.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

open SSet

/-- A Cartesian edge lifts a diagram on the join with the edge when its
restriction at the target is already lifted. -/
private theorem exists_join_lift_of_isCartesianEdge {K E B : SSet.{u}} {p : E ⟶ B}
    {e : (Δ[1] : SSet.{u}) ⟶ E} (he : IsCartesianEdge p e)
    (a : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ E)
    (c : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ B)
    (ha : simplicialJoinInr K Δ[0] ≫ a = stdSimplex.δ (0 : Fin 2) ≫ e)
    (hc : simplicialJoinInr K Δ[1] ≫ c = e ≫ p)
    (h : a ≫ p = simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ c) :
    ∃ l : simplicialJoin K (Δ[1] : SSet.{u}) ⟶ E,
      simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ l = a ∧ l ≫ p = c := by
  let P : SSet.{u} := Δ[0]
  let I : SSet.{u} := Δ[1]
  let k : P ⟶ I := stdSimplex.δ (0 : Fin 2)
  let adjP := simplicialJoinUnderRightAdjunction P
  let adjI := simplicialJoinUnderRightAdjunction I
  let A : (simplicialJoinUnderRight P).obj K ⟶ Under.mk (k ≫ e) := Under.homMk a ha
  let C : (simplicialJoinUnderRight I).obj K ⟶ Under.mk (e ≫ p) := Under.homMk c hc
  let aMap : K ⟶ leftJoinExtensions (k ≫ e) := adjP.homEquiv K (Under.mk (k ≫ e)) A
  let cMap : K ⟶ leftJoinExtensions (e ≫ p) := adjI.homEquiv K (Under.mk (e ≫ p)) C
  let f := leftJoinExtensionsPostcomp (k ≫ e) p ≫ (leftJoinExtensionsAssocIso k e p).hom
  let g := leftJoinExtensionsRestrict k (e ≫ p)
  have hCompat : aMap ≫ f = cMap ≫ g := by
    let APost := A ≫ Under.homMk (V := Under.mk ((k ≫ e) ≫ p)) p rfl
    let AAssoc : (simplicialJoinUnderRight P).obj K ⟶ Under.mk (k ≫ e ≫ p) :=
      Under.homMk APost.right ((Under.w APost).trans (Category.assoc k e p))
    have hPost : aMap ≫ leftJoinExtensionsPostcomp (k ≫ e) p =
        adjP.homEquiv K (Under.mk ((k ≫ e) ≫ p)) APost :=
      leftJoinExtensionsPostcomp_homEquiv (k ≫ e) p A
    have hRest : cMap ≫ g = adjP.homEquiv K (Under.mk (k ≫ e ≫ p))
        (restrictJoinUnderRight k (e ≫ p) C) :=
      leftJoinExtensionsRestrict_homEquiv k (e ≫ p) C
    let aAssocMap : K ⟶ leftJoinExtensions (k ≫ e ≫ p) :=
      adjP.homEquiv K (Under.mk (k ≫ e ≫ p)) AAssoc
    have hAssoc : adjP.homEquiv K (Under.mk ((k ≫ e) ≫ p)) APost ≫
        (leftJoinExtensionsAssocIso k e p).hom = aAssocMap :=
      leftJoinExtensionsAssocIso_homEquiv k e p APost
    have hSame : AAssoc = restrictJoinUnderRight k (e ≫ p) C :=
      Under.UnderMorphism.ext h
    have hMap : aAssocMap = cMap ≫ g :=
      (congrArg (adjP.homEquiv K (Under.mk (k ≫ e ≫ p))) hSame).trans hRest.symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (leftJoinExtensionsAssocIso k e p).hom) hPost).trans (hAssoc.trans hMap))
  let d : K ⟶ pullback f g := pullback.lift aMap cMap hCompat
  let q : leftJoinExtensions e ⟶ pullback f g := leftJoinExtensionsRelativeComparison k e p
  have hq : (monomorphisms SSet.{u}).rlp q := he
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hq
  let L := (adjI.homEquiv K (Under.mk e)).symm (d ≫ s)
  have hL : adjI.homEquiv K (Under.mk e) L = d ≫ s := Equiv.apply_symm_apply _ _
  have hdq : (d ≫ s) ≫ q = d :=
    (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) hs).trans (Category.comp_id d))
  have hFirst : (d ≫ s) ≫ leftJoinExtensionsRestrict k e = aMap := calc
    _ = ((d ≫ s) ≫ q) ≫ pullback.fst f g :=
      (congrArg ((d ≫ s) ≫ ·) (leftJoinExtensionsRelativeComparison_fst k e p).symm).trans
        (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ pullback.fst f g) hdq).trans (pullback.lift_fst _ _ _)
  have hSecond : (d ≫ s) ≫ leftJoinExtensionsPostcomp e p = cMap := calc
    _ = ((d ≫ s) ≫ q) ≫ pullback.snd f g :=
      (congrArg ((d ≫ s) ≫ ·) (leftJoinExtensionsRelativeComparison_snd k e p).symm).trans
        (Category.assoc _ _ _).symm
    _ = _ := (congrArg (· ≫ pullback.snd f g) hdq).trans (pullback.lift_snd _ _ _)
  have hRestrict : restrictJoinUnderRight k e L = A := by
    apply (adjP.homEquiv K (Under.mk (k ≫ e))).injective
    exact (leftJoinExtensionsRestrict_homEquiv k e L).symm.trans
      ((congrArg (· ≫ leftJoinExtensionsRestrict k e) hL).trans hFirst)
  have hPost : L ≫ Under.homMk (V := Under.mk (e ≫ p)) p rfl = C := by
    apply (adjI.homEquiv K (Under.mk (e ≫ p))).injective
    exact (leftJoinExtensionsPostcomp_homEquiv e p L).symm.trans
      ((congrArg (· ≫ leftJoinExtensionsPostcomp e p) hL).trans hSecond)
  exact ⟨L.right, congrArg Under.Hom.right hRestrict, congrArg Under.Hom.right hPost⟩

private theorem joinOfPoints_source :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
  apply (Iso.comp_inv_eq _).2
  symm
  rw [simplicialJoinStdIso_inl]
  apply congrArg SSet.stdSimplex.map
  ext j
  fin_cases j
  rfl

private theorem joinOfPoints_target :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
  apply (Iso.comp_inv_eq _).2
  symm
  rw [simplicialJoinStdIso_inr]
  apply congrArg SSet.stdSimplex.map
  ext j
  fin_cases j
  rfl

/-- The actual fiber of a Cartesian fibration over an initial vertex of a quasicategory
is `κ`-filtered whenever its total space is `κ`-filtered. -/
theorem isKappaFiltered_initialFiber_of_cartesianFibrations
    {E B : SSet.{u}} [B.Quasicategory] {κ : Cardinal.{v}} (p : E ⟶ B)
    (hp : cartesianFibrations p) (hE : IsKappaFiltered E κ) (b : B _⦋0⦌) (hb : IsInitial B b) :
    IsKappaFiltered (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) κ := by
  let P : SSet.{u} := Δ[0]
  let I : SSet.{u} := Δ[1]
  let bMap : P ⟶ B := SSet.const b
  let : P.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 P) stdSimplex.isTerminalObj₀).2 ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration (pullback.snd p bMap) := ⟨innerFibrations.pullback_snd p bMap hp.1⟩
  change IsKappaFiltered (pullback p bMap) κ
  refine ⟨quasicategory_of_innerFibration (pullback.snd p bMap), hE.isRegular, ?_⟩
  intro K hK d
  let A := simplicialJoin K P
  let i := simplicialJoinInl K P
  let j := simplicialJoinInr K P
  obtain ⟨a, ha⟩ := hE.extend hK (d ≫ pullback.fst p bMap)
  let yMap : P ⟶ B := (j ≫ a) ≫ p
  let y := yonedaEquiv yMap
  have hy : (SSet.const y : P ⟶ B) = yMap := by
    rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have haB : i ≫ (a ≫ p) = SSet.const b := by
    rw [← Category.assoc, show i ≫ a = _ from ha, Category.assoc, pullback.condition,
      ← Category.assoc]
    exact comp_const _ _
  let aMapping := (rightMappingSpaceHomEquiv K b y).symm
    ⟨a ≫ p, haB, (Category.assoc _ _ _).symm.trans hy.symm⟩
  have hi : Mono i := mono_rightConeInclusion K
  let sq : CommSq aMapping i (terminal.from (rightMappingSpace b y)) (terminal.from A) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨lift⟩ := ((isInitial_iff_rlp_monomorphisms_rightMappingSpace b).1 hb y i
    (show (monomorphisms SSet.{u}) i from inferInstance)).sq_hasLift sq |>.exists_lift
  let m := rightMappingSpaceHomEquiv A b y lift.l
  let mMap : simplicialJoin A P ⟶ B := m.val
  have hm : simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ mMap = a ≫ p := by
    have h := rightMappingSpaceHomEquiv_naturality b y i lift.l
    rw [show i ≫ lift.l = aMapping from lift.fac_left] at h
    exact h.symm.trans (congrArg Subtype.val (Equiv.apply_symm_apply _ _))
  let z := yonedaEquiv (j ≫ lift.l)
  let β := rightMappingSpaceVertexEquiv b y z
  let βMap : I ⟶ B := yonedaEquiv.symm β.edge
  have hβTarget : stdSimplex.δ (0 : Fin 2) ≫ βMap = yMap := by
    change stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm β.edge = yMap
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq, yonedaEquiv_symm_zero, hy]
  obtain ⟨e, heTarget, heProjection, he⟩ := hp.2 (j ≫ a) βMap hβTarget.symm
  let s := simplicialJoinStdIso.{u} 0 0
  let assoc := simplicialJoinAssociator K P P
  let c : simplicialJoin K I ⟶ B :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ s.inv) ≫ assoc.inv ≫ mMap
  have hcTarget : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ c = a ≫ p := by
    change _ ≫ (simplicialJoinBifunctor.map (𝟙 K ×ₘ s.inv) ≫ assoc.inv ≫ mMap) = _
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      show stdSimplex.δ (0 : Fin 2) ≫ s.inv = simplicialJoinInr P P from joinOfPoints_target,
      ← simplicialJoinMapInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc]
    exact hm
  have hcSource : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ c =
      SSet.const b := by
    change _ ≫ (simplicialJoinBifunctor.map (𝟙 K ×ₘ s.inv) ≫ assoc.inv ≫ mMap) = _
    rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp,
      show stdSimplex.δ (1 : Fin 2) ≫ s.inv = simplicialJoinInl P P from joinOfPoints_source,
      ← simplicialJoinInl_comp_associator, Category.assoc, Iso.hom_inv_id_assoc]
    exact m.property.1
  have hcEdge : simplicialJoinInr K I ≫ c = e ≫ p := by
    have hz : yonedaEquiv.symm z = j ≫ lift.l := Equiv.symm_apply_apply _ _
    have hVertex : simplicialJoinBifunctor.map (j ×ₘ 𝟙 P) ≫ mMap = s.hom ≫ βMap := by
      calc
        _ = (rightMappingSpaceHomEquiv P b y (j ≫ lift.l)).val :=
          (rightMappingSpaceHomEquiv_naturality b y j lift.l).symm
        _ = _ := by rw [← hz]; exact rightMappingSpaceHomEquiv_vertex_val b y z
    change _ ≫ (simplicialJoinBifunctor.map (𝟙 K ×ₘ s.inv) ≫ assoc.inv ≫ mMap) = _
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      ← simplicialJoinMapInr_comp_associator, Category.assoc, Iso.hom_inv_id_assoc,
      hVertex, Iso.inv_hom_id_assoc, heProjection]
  obtain ⟨l, hlTarget, hlBase⟩ :=
    exists_join_lift_of_isCartesianEdge he a c heTarget.symm hcEdge hcTarget.symm
  let leftFace : simplicialJoin K P ⟶ simplicialJoin K I :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2))
  let rightFace : simplicialJoin K P ⟶ simplicialJoin K I :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2))
  have hKFace : i ≫ leftFace = i ≫ rightFace := by
    change simplicialJoinInl K P ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) =
      simplicialJoinInl K P ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2))
    simp only [simplicialJoinInl_naturality, Category.id_comp]
  let out : simplicialJoin K P ⟶ pullback p bMap :=
    pullback.lift (leftFace ≫ l) (stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, hlBase]
      exact hcSource.trans (SSet.comp_const _ _).symm)
  refine ⟨out, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  rw [Category.assoc, show out ≫ pullback.fst p bMap = leftFace ≫ l from pullback.lift_fst _ _ _,
    ← Category.assoc, show simplicialJoinInl K P ≫ leftFace = i ≫ rightFace from hKFace,
    Category.assoc, show rightFace ≫ l = a from hlTarget]
  exact ha

private theorem not_rightFibrations_terminal_walkingArrow :
    ¬ rightFibrations (terminal.from (Δ[1] : SSet.{u})) := by
  let X : SSet.{u} := Δ[1]
  let : X.Quasicategory := (isKappaFiltered_stdSimplexOne.{u, 0} Cardinal.isRegular_aleph0).quasicategory
  intro h
  let p := terminal.from X
  let e := Edge.mk' (yonedaEquiv (𝟙 X))
  let z := p.app (op ⦋0⦌) (X.δ 1 e.edge)
  have hz : (Edge.id z).edge = (e.map p).edge :=
    (SSet.yonedaEquiv (X := ⊤_ SSet.{u}) (n := ⦋1⦌)).symm.injective
      (terminalIsTerminal.hom_ext _ _)
  obtain ⟨inverse⟩ := rightFibrations_reflect_edgeInvStruct h e
    ⟨(Edge.InvStruct.invStructId z).ofEq hz⟩
  let back : (Δ[1] : SSet.{u}) ⟶ X := yonedaEquiv.symm inverse.inv.edge
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ back = stdSimplex.δ (0 : Fin 2) := by
    change stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm inverse.inv.edge = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq]
    change yonedaEquiv.symm (X.δ (0 : Fin 2) (yonedaEquiv (𝟙 X))) = _
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ back = stdSimplex.δ (1 : Fin 2) := by
    change stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm inverse.inv.edge = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq]
    change yonedaEquiv.symm (X.δ (1 : Fin 2) (yonedaEquiv (𝟙 X))) = _
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id]
  let g := stdSimplex.preimage back
  have hg : stdSimplex.map g = back := stdSimplex.map_preimage back
  have g₀ : SimplexCategory.δ (1 : Fin 2) ≫ g = SimplexCategory.δ (0 : Fin 2) :=
    stdSimplex.{u}.map_injective (by rw [Functor.map_comp, hg]; exact h₀)
  have g₁ : SimplexCategory.δ (0 : Fin 2) ≫ g = SimplexCategory.δ (1 : Fin 2) :=
    stdSimplex.{u}.map_injective (by rw [Functor.map_comp, hg]; exact h₁)
  have zero : g.toOrderHom 0 = 1 := congrArg (fun i : ⦋0⦌ ⟶ ⦋1⦌ ↦ i.toOrderHom 0) g₀
  have one : g.toOrderHom 1 = 0 := congrArg (fun i : ⦋0⦌ ⟶ ⦋1⦌ ↦ i.toOrderHom 0) g₁
  have hmono := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [zero, one] at hmono
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hmono

/-- The walking arrow over the point is a Cartesian fibration with filtered total
space and a non-Kan fiber over the initial vertex (HTT Lemma 5.3.2.6). -/
theorem exists_filtered_cartesianFibration_initialFiber_not_kanComplex
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ∃ (E B : SSet.{u}) (p : E ⟶ B) (b : B _⦋0⦌),
      B.Quasicategory ∧ cartesianFibrations p ∧ IsKappaFiltered E κ ∧ IsInitial B b ∧
        ¬ (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)).KanComplex := by
  let E : SSet.{u} := Δ[1]
  let B : SSet.{u} := ⊤_ SSet.{u}
  let p : E ⟶ B := terminal.from E
  let b : B _⦋0⦌ := yonedaEquiv (terminal.from (Δ[0] : SSet.{u}))
  let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  have hE : IsKappaFiltered E κ := isKappaFiltered_stdSimplexOne hκ
  let : E.Quasicategory := hE.quasicategory
  let : B.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 B) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  let : (SSet.opFunctor.obj E).Quasicategory := quasicategory_op
  have hp : cartesianFibrations p :=
    (cartesianFibrations_iff_op_cocartesianFibrations p).2
      (cocartesianFibrations_of_isTerminal _ (terminalIsTerminal.isTerminalObj SSet.opFunctor))
  have hb : IsInitial B b := by
    apply isInitial_iff_boundary.2
    intro n x _
    exact ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩
  refine ⟨E, B, p, b, inferInstance, hp, hE, hb, ?_⟩
  change ¬ (pullback p v).KanComplex
  intro hKan
  have hv : v = (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom :=
    terminalIsTerminal.hom_ext _ _
  have : IsIso v := hv ▸ inferInstance
  let q : E ⟶ pullback p v := inv (pullback.fst p v)
  have hF := (rightFibrations_terminal_iff_kanComplex (pullback p v)).2 hKan
  have h := rightFibrations.comp_mem q (terminal.from (pullback p v))
    (rightFibrations.of_isIso q) hF
  exact not_rightFibrations_terminal_walkingArrow
    ((terminalIsTerminal.hom_ext (q ≫ terminal.from (pullback p v)) (terminal.from E)) ▸ h)

end LeanFormalizations.Quasicategories
