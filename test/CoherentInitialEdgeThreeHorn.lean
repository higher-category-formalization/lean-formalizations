import test.CoherentFinalEdgeThreeHorn

/-!
# Filling the first 3-horn with a coherent initial edge

Reverse the standard horn and exchange the vertices of the walking
isomorphism. The filler is transported from the last 3-horn.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

local notation "δ" => SSet.stdSimplex.δ

private theorem quasicategoryOpposite (X : SSet.{u}) [SSet.Quasicategory X] :
    SSet.Quasicategory X.op := by
  let t := IsTerminal.isTerminalObj SSet.opFunctor (⊤_ SSet.{u}) terminalIsTerminal
  apply SSet.quasicategory_of_hasLiftingProperty X.op t
  intro n i hi₀ hin
  have h₀ : 0 < i.rev := Fin.pos_iff_ne_zero.2 (fun e =>
    Fin.ne_last_of_lt hin (Fin.rev_injective (e.trans (Fin.rev_last _).symm)))
  have hn : i.rev < Fin.last n := Fin.lt_last_iff_ne_last.2 (fun e =>
    Fin.ne_zero_of_lt hi₀ (Fin.rev_injective (e.trans (Fin.rev_zero _).symm)))
  have w : t.from X.op = SSet.opFunctor.map (terminal.from X) := t.hom_ext _ _
  rw [w]
  have h := (oppositeHornLiftingIff (terminal.from X) n i.rev).2
    (SSet.Quasicategory.hasLiftingProperty X terminalIsTerminal h₀ hn)
  have hi : i.rev.rev = i := Fin.rev_rev _
  exact hi ▸ h

-- In the codiscrete nerve, an opposite simplex reverses its list of vertices.
-- Exchanging the two vertices as well identifies the forward edges.
set_option backward.isDefEq.respectTransparency.types false in
private def walkingIsoReverse : SSet.coherentIso.{u} ⟶ SSet.coherentIso.{u}.op where
  app d := ↾fun x => SSet.opObjEquiv.symm ((Codiscrete.equivFun (X := ULift.{u} Bool)).symm
    (fun i => ⟨!((Codiscrete.equivFun x) i.rev).down⟩))
  naturality {d d'} f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply SSet.opObjEquiv.injective
    apply (Codiscrete.equivFun (X := ULift.{u} Bool)).injective
    funext i
    change (ULift.up (!((x.obj (f.unop.toOrderHom i.rev)).as.down))) =
      (ULift.up (!((x.obj (((SimplexCategory.rev.map f.unop).toOrderHom i).rev)).as.down)))
    rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

private noncomputable abbrev forwardEdge : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

set_option backward.isDefEq.respectTransparency.types false in
private theorem forwardEdge_reverse :
    forwardEdge.{u} ≫ walkingIsoReverse =
      (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ≫ SSet.opFunctor.map forwardEdge := by
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  apply (Codiscrete.equivFun (X := ULift.{u} Bool)).injective
  funext i
  fin_cases i <;> rfl

/-- The initial edge (vertices 0 and 1) in the first 3-horn, through face 013. -/
abbrev firstThreeHornInitialEdge : (Δ[1] : SSet.{u}) ⟶ Λ[3, (0 : Fin 4)] :=
  δ 2 ≫ SSet.horn.ι 0 2 (by decide)

set_option backward.isDefEq.respectTransparency.types false in
private theorem standardEdges_reverse :
    (δ 0 ≫ δ (1 : Fin 4)) ≫ (SSet.stdSimplex.opIso.{u} ⦋3⦌).inv =
      (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ≫ SSet.opFunctor.map (δ 2 ≫ δ (2 : Fin 4)) := by
  ext d : 1
  obtain ⟨⟨d⟩⟩ := d
  apply ConcreteCategory.hom_ext
  intro x
  apply SSet.opObjEquiv.injective
  apply SSet.stdSimplex.ext
  intro i
  change ((1 : Fin 4).succAbove ((0 : Fin 3).succAbove (x i.rev))).rev =
    (2 : Fin 4).succAbove ((2 : Fin 3).succAbove ((x i.rev).rev))
  generalize x i.rev = j
  fin_cases j <;> rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem firstLastEdges_reverse :
    lastThreeHornFinalEdge.{u} ≫ (oppositeHornArrowIso.{u} 3 0).hom.left =
      (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ≫ SSet.opFunctor.map firstThreeHornInitialEdge := by
  let e := oppositeHornArrowIso.{u} 3 0
  let k := SSet.opFunctor.map Λ[3, (0 : Fin 4)].ι
  have : Mono k := by
    change Mono (Λ[3, (0 : Fin 4)].op.ι)
    infer_instance
  apply (cancel_mono k).1
  have w : e.hom.left ≫ k = Λ[3, (3 : Fin 4)].ι ≫ (SSet.stdSimplex.opIso.{u} ⦋3⦌).inv :=
    e.hom.w
  change (lastThreeHornFinalEdge ≫ e.hom.left) ≫ k =
    ((SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ≫ SSet.opFunctor.map firstThreeHornInitialEdge) ≫ k
  have hl : lastThreeHornFinalEdge.{u} ≫ Λ[3, (3 : Fin 4)].ι = δ 0 ≫ δ 1 := by
    simp only [lastThreeHornFinalEdge, Category.assoc, SSet.horn.ι_ι]
  have hf : firstThreeHornInitialEdge.{u} ≫ Λ[3, (0 : Fin 4)].ι = δ 2 ≫ δ 2 := by
    simp only [firstThreeHornInitialEdge, Category.assoc, SSet.horn.ι_ι]
  rw [Category.assoc, w, ← Category.assoc, hl, standardEdges_reverse, ← hf,
    SSet.opFunctor.map_comp]
  exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- A coherent extension of the initial edge suffices to fill the first 3-horn. -/
theorem fillFirstThreeHornOfCoherentInitialEdge {X : SSet.{u}} [SSet.Quasicategory X]
    (f : (Λ[3, (0 : Fin 4)] : SSet.{u}) ⟶ X) (g : SSet.coherentIso.{u} ⟶ X)
    (h : firstThreeHornInitialEdge ≫ f = SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge ≫ g) :
    ∃ V : (Δ[3] : SSet.{u}) ⟶ X, Λ[3, (0 : Fin 4)].ι ≫ V = f := by
  have := quasicategoryOpposite X
  let e := oppositeHornArrowIso.{u} 3 0
  let fo := e.hom.left ≫ SSet.opFunctor.map f
  let go := walkingIsoReverse ≫ SSet.opFunctor.map g
  have hw : lastThreeHornFinalEdge ≫ fo = forwardEdge ≫ go := by
    calc
      lastThreeHornFinalEdge ≫ fo =
          (lastThreeHornFinalEdge ≫ e.hom.left) ≫ SSet.opFunctor.map f := (Category.assoc ..).symm
      _ = (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv ≫
          SSet.opFunctor.map (firstThreeHornInitialEdge ≫ f) := by
        rw [firstLastEdges_reverse]
        simp only [firstThreeHornInitialEdge, SSet.opFunctor.map_comp, Category.assoc]
      _ = forwardEdge ≫ go := by
        rw [h, SSet.opFunctor.map_comp, ← Category.assoc, ← forwardEdge_reverse, Category.assoc]
  obtain ⟨Vo, hVo⟩ := fillLastThreeHornOfCoherentFinalEdge fo go hw
  let V := SSet.opEquivalence.fullyFaithfulFunctor.preimage
    ((SSet.stdSimplex.opIso.{u} ⦋3⦌).hom ≫ Vo)
  refine ⟨V, SSet.opEquivalence.fullyFaithfulFunctor.map_injective ?_⟩
  change SSet.opFunctor.map (Λ[3, (0 : Fin 4)].ι ≫ V) = SSet.opFunctor.map f
  rw [SSet.opFunctor.map_comp]
  have w : e.hom.left ≫ SSet.opFunctor.map Λ[3, (0 : Fin 4)].ι =
      Λ[3, (3 : Fin 4)].ι ≫ (SSet.stdSimplex.opIso.{u} ⦋3⦌).inv := e.hom.w
  have hv : SSet.opFunctor.map V = (SSet.stdSimplex.opIso.{u} ⦋3⦌).hom ≫ Vo :=
    SSet.opEquivalence.fullyFaithfulFunctor.map_preimage _
  rw [hv]
  apply (cancel_epi e.hom.left).1
  rw [← Category.assoc, w]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, fo] using hVo

theorem relativeSectionsFillFirstThreeHornOfCoherentInitialEdge {A D E : SSet.{u}} (p : E ⟶ D)
    (hp : LeftFibrationLifting p ∨ RightFibrationLifting p) (a : A ⟶ D)
    (f : (Λ[3, (0 : Fin 4)] : SSet.{u}) ⟶ relativeSections p a)
    (g : SSet.coherentIso.{u} ⟶ relativeSections p a)
    (h : firstThreeHornInitialEdge ≫ f = SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge ≫ g) :
    ∃ V : (Δ[3] : SSet.{u}) ⟶ relativeSections p a, Λ[3, (0 : Fin 4)].ι ≫ V = f := by
  have := (relativeSectionsOneSidedQuasicategoryAndHomotopyIsos p hp a).1
  exact fillFirstThreeHornOfCoherentInitialEdge f g h

/-- A map from the walking isomorphism implies invertibility in the homotopy category. -/
theorem edgeIsIsoOfCoherentExtension {X : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y)
    (g : SSet.coherentIso.{u} ⟶ X) (h : g.app (op ⦋1⦌) SSet.coherentIso.hom.edge = e.edge) :
    IsIso (SSet.HomotopyCategory.homMk e) := by
  let I := SSet.coherentIso.invStructOfEqMapHom h.symm
  exact ⟨⟨SSet.HomotopyCategory.homMk I.inv,
    by simpa using SSet.HomotopyCategory.homMk_comp_homMk I.homInvId,
    by simpa using SSet.HomotopyCategory.homMk_comp_homMk I.invHomId⟩⟩

/-- In an ordinary nerve the extension is induced by the functor classifying the isomorphism. -/
theorem nerveIsomorphismExtendsToCoherentIso {C : Type u} [Category.{0} C] {x y : C}
    (e : x ⟶ y) [IsIso e] :
    ∃ g : SSet.coherentIso.{u} ⟶ nerve C,
      g.app (op ⦋1⦌) SSet.coherentIso.hom.edge = ComposableArrows.mk₁ e := by
  let F := WalkingIso.fromIso.{u} (asIso e)
  refine ⟨nerveMap F, ?_⟩
  change (nerveMap F).app (op ⦋1⦌) (ComposableArrows.mk₁ WalkingIso.iso.hom) = _
  rw [nerveMap_app_mk₁]
  rfl

#print axioms fillFirstThreeHornOfCoherentInitialEdge
#print axioms relativeSectionsFillFirstThreeHornOfCoherentInitialEdge
#print axioms edgeIsIsoOfCoherentExtension
#print axioms nerveIsomorphismExtendsToCoherentIso

end HCF.RelativeSectionRestriction
