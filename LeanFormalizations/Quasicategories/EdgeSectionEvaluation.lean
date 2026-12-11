module

public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
public import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-!
# Endpoint evaluation of sections over an edge

A section over a point identifies with the actual vertex fiber. For a
left fibration, evaluation at the source of a fixed base edge is a trivial
Kan fibration and evaluation at its target is a Kan fibration.

[HTT Proposition 2.1.3.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L427-L500)
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private noncomputable def pointTensorNatIso : tensorLeft (Δ[0] : SSet.{u}) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun K ↦
    { hom := snd Δ[0] K
      inv := lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)
      hom_inv_id := by
        apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp
      inv_hom_id := by simp }) (by
    intro K L f
    exact CartesianMonoidalCategory.whiskerLeft_snd Δ[0] f)

/-- Cotensoring by the standard point is naturally isomorphic to the identity. -/
noncomputable def pointCotensorNatIso : ihom (Δ[0] : SSet.{u}) ≅ 𝟭 _ :=
  conjugateIsoEquiv (ihom.adjunction (Δ[0] : SSet.{u})) (Adjunction.id (C := SSet.{u}))
    pointTensorNatIso.symm

/-- The point cotensor comparison evaluates at the unique vertex of the standard point. -/
theorem pointCotensorNatIso_hom_app (X : SSet.{u}) :
    pointCotensorNatIso.hom.app X =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[0]).app X := by
  have h := conjugateEquiv_counit (ihom.adjunction (Δ[0] : SSet.{u}))
    (Adjunction.id (C := SSet.{u})) pointTensorNatIso.inv X
  change pointCotensorNatIso.hom.app X ≫ 𝟙 X = _ at h
  exact (Category.comp_id _).symm.trans h

private theorem functionSpaceDiagramPoint_pointCotensorNatIso {Y : SSet.{u}} (v : Δ[0] ⟶ Y) :
    functionSpaceDiagramPoint v ≫ pointCotensorNatIso.hom.app Y = v := by
  let d := functionSpaceDiagramPoint v
  have h := pointTensorNatIso.inv.naturality d
  change d ≫ pointTensorNatIso.inv.app _ = pointTensorNatIso.inv.app _ ≫ Δ[0] ◁ d at h
  have hu : uncurry d = fst Δ[0] Δ[0] ≫ v := by
    simpa only [stdSimplex.isTerminalObj₀.hom_ext
      (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) (𝟙 _),
      Category.id_comp] using uncurry_functionSpaceDiagramPoint v Δ[0]
  change d ≫ pointCotensorNatIso.hom.app Y = v
  calc
    d ≫ pointCotensorNatIso.hom.app Y =
        (d ≫ pointTensorNatIso.inv.app _) ≫ (ihom.ev Δ[0]).app Y := by
      exact (congrArg (d ≫ ·) (pointCotensorNatIso_hom_app Y)).trans
        (Category.assoc _ _ _).symm
    _ = pointTensorNatIso.inv.app Δ[0] ≫ uncurry d :=
      (congrArg (· ≫ (ihom.ev Δ[0]).app Y) h).trans (Category.assoc _ _ _)
    _ = v := by
      rw [hu]
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[0] : SSet.{u})) ≫
        fst Δ[0] Δ[0] ≫ v = v
      rw [← Category.assoc, CartesianMonoidalCategory.lift_fst,
        stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _),
        Category.id_comp]

private theorem isPullback_pointSectionSpace {X Y : SSet.{u}} (p : X ⟶ Y) (v : Δ[0] ⟶ Y) :
    IsPullback (pullback.fst ((ihom Δ[0]).map p) (functionSpaceDiagramPoint v) ≫
      pointCotensorNatIso.hom.app X)
      (pullback.snd ((ihom Δ[0]).map p) (functionSpaceDiagramPoint v)) p v := by
  refine (IsPullback.of_hasPullback ((ihom Δ[0]).map p) (functionSpaceDiagramPoint v)).of_iso
    (Iso.refl _) (pointCotensorNatIso.app X) (Iso.refl _) (pointCotensorNatIso.app Y)
    (by simp) (by simp) (pointCotensorNatIso.hom.naturality p) ?_
  rw [Iso.refl_hom, Category.id_comp]
  exact functionSpaceDiagramPoint_pointCotensorNatIso v

/-- A section over a point is identified with the actual pullback vertex fiber. -/
noncomputable def pointSectionSpaceIso {X Y : SSet.{u}} (p : X ⟶ Y) (v : Δ[0] ⟶ Y) :
    sectionSpace p v ≅ pullback p v :=
  (isPullback_pointSectionSpace p v).isoPullback

/-- The first projection evaluates at the standard point. -/
@[reassoc]
theorem pointSectionSpaceIso_hom_fst {X Y : SSet.{u}} (p : X ⟶ Y) (v : Δ[0] ⟶ Y) :
    (pointSectionSpaceIso p v).hom ≫ pullback.fst p v =
      pullback.fst ((ihom Δ[0]).map p) (functionSpaceDiagramPoint v) ≫
        pointCotensorNatIso.hom.app X :=
  (isPullback_pointSectionSpace p v).isoPullback_hom_fst

/-- The second projection is the same map to the standard point. -/
@[reassoc]
theorem pointSectionSpaceIso_hom_snd {X Y : SSet.{u}} (p : X ⟶ Y) (v : Δ[0] ⟶ Y) :
    (pointSectionSpaceIso p v).hom ≫ pullback.snd p v =
      pullback.snd ((ihom Δ[0]).map p) (functionSpaceDiagramPoint v) :=
  (isPullback_pointSectionSpace p v).isoPullback_hom_snd

/-- Evaluation on an endpoint of a prescribed base edge takes values in its strict vertex fiber.
The coface index `1` selects the source and `0` selects the target. -/
@[expose]
noncomputable def edgeSectionEvaluation {X Y : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y)
    (i : Fin 2) :
    sectionSpace p g ⟶ pullback p (stdSimplex.δ i ≫ g) :=
  sectionSpaceRestriction (stdSimplex.δ i) p g ≫ (pointSectionSpaceIso p _).hom

private def initialVertexHornIso : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet) := by
  have hh : horn.{u} 1 (0 : Fin 2) = stdSimplex.face {(1 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn 1 0 (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨i, hi⟩
    fin_cases i
    · exact (hi rfl).elim
    · exact le_rfl
  exact stdSimplex.faceSingletonComplIso 1 ≪≫ Subcomplex.eqToIso hh.symm

private theorem leftAnodyneExtensions_initialEndpoint :
    leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have h : initialVertexHornIso.{u}.hom ≫ (horn 1 0).ι = stdSimplex.δ (1 : Fin 2) := by
    dsimp only [initialVertexHornIso]
    rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
      stdSimplex.faceSingletonComplIso_hom_ι]
  rw [← h]
  change leftFibrations.llp _
  refine leftFibrations.llp.comp_mem _ _ (llp_of_isIso _ _) ?_
  intro E F q hq
  exact hq _ (leftHornInclusions.intro 0 (by decide))

/-- The source evaluation of sections over an edge of a left fibration is a trivial Kan fibration. -/
theorem rlp_monomorphisms_edgeSectionEvaluation_source {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : Δ[1] ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p g 1) := by
  let i := stdSimplex.δ.{u} (1 : Fin 2)
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨k, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g q
  have hπ := rlp_monomorphisms_internalHomComparison_of_leftAnodyne
    leftAnodyneExtensions_initialEndpoint hp q
  have hR := ((monomorphisms SSet.{u}).rlp).of_isPullback h hπ
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _ hR (rlp_of_isIso _ _)

/-- The target evaluation of sections over an edge of a left fibration is a left fibration. -/
theorem leftFibrations_edgeSectionEvaluation_target {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : Δ[1] ⟶ Y) :
    leftFibrations (edgeSectionEvaluation p g 0) := by
  let i := stdSimplex.δ.{u} (0 : Fin 2)
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨k, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g q
  have hR := leftFibrations.of_isPullback h (leftFibrations_internalHomComparison hp q)
  exact leftFibrations.comp_mem _ _ hR (rlp_of_isIso _ _)

/-- The target evaluation is Kan because its target is the Kan vertex fiber. -/
theorem fibration_edgeSectionEvaluation_target {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : Δ[1] ⟶ Y) :
    Fibration (edgeSectionEvaluation p g 0) := by
  let : KanComplex (Δ[0] : SSet.{u}) := by
    have h : (fibrations SSet.{u}) (terminal.from (Δ[0] : SSet.{u})) := by
      let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso
        (terminalIsTerminal : IsTerminal (⊤_ SSet.{u}))
      rw [terminalIsTerminal.hom_ext (terminal.from (Δ[0] : SSet.{u})) e.hom]
      exact (fibrations SSet.{u}).of_isIso _
    exact (isFibrant_iff _).2 ((HomotopicalAlgebra.fibration_iff _).2 h)
  let : KanComplex (pullback p (stdSimplex.δ (0 : Fin 2) ≫ g)) :=
    kanComplex_pullback_of_leftFibrations p hp _
  exact fibration_of_leftFibrations_of_kanComplex _
    (leftFibrations_edgeSectionEvaluation_target p hp g)

end LeanFormalizations.Quasicategories
