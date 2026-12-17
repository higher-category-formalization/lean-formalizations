module

public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
public import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
public import LeanFormalizations.Quasicategories.RightAnodyneCylinderEndpoint
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Endpoint evaluation of sections over an edge

A section over a point identifies with the actual vertex fiber. For a
left fibration, evaluation at the source of a fixed base edge is a trivial
Kan fibration and evaluation at its target is a Kan fibration. For a
right fibration, the two endpoint properties are exchanged. In particular,
transport along an edge of a Kan fibration has a coherent homotopy inverse.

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

/-- Restriction to a point over a diagram, with values in the actual vertex fiber. -/
@[expose]
noncomputable def pointSectionEvaluation {B X Y : SSet.{u}} (p : X ⟶ Y) (g : B ⟶ Y)
    (i : (Δ[0] : SSet.{u}) ⟶ B) : sectionSpace p g ⟶ pullback p (i ≫ g) :=
  sectionSpaceRestriction i p g ≫ (pointSectionSpaceIso p _).hom

/-- Evaluation on an endpoint of a prescribed base edge takes values in its strict vertex fiber.
The coface index `1` selects the source and `0` selects the target. -/
@[expose]
noncomputable def edgeSectionEvaluation {X Y : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y)
    (i : Fin 2) :
    sectionSpace p g ⟶ pullback p (stdSimplex.δ i ≫ g) :=
  pointSectionEvaluation p g (stdSimplex.δ i)

/-- The first horn of the walking edge is its source vertex. -/
def initialVertexHornIso : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet) := by
  have hh : horn.{u} 1 (0 : Fin 2) = stdSimplex.face {(1 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn 1 0 (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨i, hi⟩
    fin_cases i
    · exact (hi rfl).elim
    · exact le_rfl
  exact stdSimplex.faceSingletonComplIso 1 ≪≫ Subcomplex.eqToIso hh.symm

/-- The identification with the first horn gives the actual source coface. -/
theorem initialVertexHornIso_hom_ι :
    initialVertexHornIso.{u}.hom ≫ (horn 1 0).ι = stdSimplex.δ (1 : Fin 2) := by
  dsimp only [initialVertexHornIso]
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
    stdSimplex.faceSingletonComplIso_hom_ι]

/-- The source inclusion of the standard edge is left anodyne. -/
theorem leftAnodyneExtensions_initialEndpoint :
    leftAnodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  rw [← initialVertexHornIso_hom_ι]
  change leftFibrations.llp _
  refine leftFibrations.llp.comp_mem _ _ (llp_of_isIso _ _) ?_
  intro E F q hq
  exact hq _ (leftHornInclusions.intro 0 (by decide))

/-- In a left fibration, evaluation at a left-anodyne point inclusion is trivial Kan. -/
theorem rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne
    {B X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p) (g : B ⟶ Y)
    (i : (Δ[0] : SSet.{u}) ⟶ B) (hi : leftAnodyneExtensions i) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pointSectionEvaluation p g i) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨k, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g q
  have hπ := rlp_monomorphisms_internalHomComparison_of_leftAnodyne hi hp q
  have hR := ((MorphismProperty.monomorphisms SSet.{u}).rlp).of_isPullback h hπ
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp).comp_mem _ _ hR
    (MorphismProperty.rlp_of_isIso _ _)

/-- The source evaluation of sections over an edge of a left fibration is a trivial Kan fibration. -/
theorem rlp_monomorphisms_edgeSectionEvaluation_source {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : Δ[1] ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p g 1) :=
  rlp_monomorphisms_pointSectionEvaluation_of_leftAnodyne p hp g (stdSimplex.δ 1)
    leftAnodyneExtensions_initialEndpoint

/-- The target evaluation of sections over an edge of a left fibration is a left fibration. -/
theorem leftFibrations_edgeSectionEvaluation_target {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : Δ[1] ⟶ Y) :
    leftFibrations (edgeSectionEvaluation p g 0) := by
  let i := stdSimplex.δ.{u} (0 : Fin 2)
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨k, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g q
  have hR := leftFibrations.of_isPullback h (leftFibrations_internalHomComparison hp q)
  exact leftFibrations.comp_mem _ _ hR (rlp_of_isIso _ _)

/-- The standard point is a Kan complex. -/
theorem kanComplex_standardPoint : KanComplex (Δ[0] : SSet.{u}) := by
  have h : (fibrations SSet.{u}) (terminal.from (Δ[0] : SSet.{u})) := by
    let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso
      (terminalIsTerminal : IsTerminal (⊤_ SSet.{u}))
    rw [terminalIsTerminal.hom_ext (terminal.from (Δ[0] : SSet.{u})) e.hom]
    exact (fibrations SSet.{u}).of_isIso _
  exact (isFibrant_iff _).2 ((HomotopicalAlgebra.fibration_iff _).2 h)

/-- The target evaluation is Kan because its target is the Kan vertex fiber. -/
theorem fibration_edgeSectionEvaluation_target {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : Δ[1] ⟶ Y) :
    Fibration (edgeSectionEvaluation p g 0) := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : KanComplex (pullback p (stdSimplex.δ (0 : Fin 2) ≫ g)) :=
    kanComplex_pullback_of_leftFibrations p hp _
  exact fibration_of_leftFibrations_of_kanComplex _
    (leftFibrations_edgeSectionEvaluation_target p hp g)


/-- The inclusion of the terminal vertex of the standard edge is right anodyne. -/
theorem rightAnodyneExtensions_terminalEndpoint :
    rightAnodyneExtensions (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  let e := pointTensorNatIso.{u}.app (Δ[1] : SSet.{u})
  have h : SSet.ι₁ ≫ e.hom = stdSimplex.δ (0 : Fin 2) := by
    change SSet.ι₁ ≫ snd (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) = _
    rw [SSet.ι₁_snd, stdSimplex.δ_zero_eq_const]
  rw [← h]
  change rightFibrations.llp _
  exact rightFibrations.llp.comp_mem _ _
    (rightAnodyneExtensions_terminalCylinderEndpoint (Δ[0] : SSet.{u})) (llp_of_isIso _ _)

/-- In a right fibration, evaluation at a right-anodyne point inclusion is trivial Kan. -/
theorem rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne
    {B X Y : SSet.{u}} (p : X ⟶ Y) (hp : rightFibrations p) (g : B ⟶ Y)
    (i : (Δ[0] : SSet.{u}) ⟶ B) (hi : rightAnodyneExtensions i) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pointSectionEvaluation p g i) := by
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨k, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g q
  have hπ := rlp_monomorphisms_internalHomComparison_of_rightAnodyne hi hp q
  have hR := ((MorphismProperty.monomorphisms SSet.{u}).rlp).of_isPullback h hπ
  exact ((MorphismProperty.monomorphisms SSet.{u}).rlp).comp_mem _ _ hR
    (MorphismProperty.rlp_of_isIso _ _)

/-- For a right fibration, target evaluation of sections over an edge is a trivial Kan fibration. -/
theorem rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (edgeSectionEvaluation p g 0) :=
  rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne p hp g (stdSimplex.δ 0)
    rightAnodyneExtensions_terminalEndpoint

/-- For a right fibration, source evaluation of sections over an edge is a Kan fibration. -/
theorem fibration_edgeSectionEvaluation_source_of_rightFibrations {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : rightFibrations p) (g : Δ[1] ⟶ Y) :
    Fibration (edgeSectionEvaluation p g 1) := by
  let i := stdSimplex.δ.{u} (1 : Fin 2)
  let q := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨k, _, _, h⟩ := isPullback_sectionSpaceRestriction i p g q
  have hR := rightFibrations.of_isPullback h (rightFibrations_internalHomComparison hp q)
  have he : rightFibrations (edgeSectionEvaluation p g 1) :=
    rightFibrations.comp_mem _ _ hR (rlp_of_isIso _ _)
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : KanComplex (pullback p (i ≫ g)) := kanComplex_pullback_of_rightFibrations p hp _
  exact fibration_of_rightFibrations_of_kanComplex _ he

private theorem coherentEndpoint_comp_whiskerRight {A B : SSet.{u}} (f : A ⟶ B)
    (x : coherentIso.{u} _⦋0⦌) :
    lift (𝟙 A) (SSet.const x) ≫ f ▷ coherentIso =
      f ≫ lift (𝟙 B) (SSet.const x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [SSet.comp_const]

private theorem exists_coherentTransportInverse_of_trivial_projections
    {E A B : SSet.{u}} (q : E ⟶ A) (r : E ⟶ B)
    (hq : (monomorphisms SSet.{u}).rlp q) (hr : (monomorphisms SSet.{u}).rlp r)
    (s : A ⟶ E) (hs : s ≫ q = 𝟙 A) :
    ∃ (t : B ⟶ E) (HA : A ⊗ coherentIso.{u} ⟶ A) (HB : B ⊗ coherentIso.{u} ⟶ B),
      t ≫ r = 𝟙 B ∧
      lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ HA = (s ≫ r) ≫ (t ≫ q) ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ HA = 𝟙 A ∧
      lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ HB = (t ≫ q) ≫ (s ≫ r) ∧
      lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ HB = 𝟙 B := by
  obtain ⟨t, Hr, ht, hr₀, hr₁, _⟩ := exists_coherentSection_of_rlp_monomorphisms hr
  obtain ⟨Hq, hq₀, hq₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hq
    (by rw [Category.assoc, hs, Category.comp_id]) (Category.id_comp q)
  refine ⟨t, s ▷ coherentIso ≫ Hr ≫ q, t ▷ coherentIso ≫ Hq ≫ r, ht, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc (lift _ _) (s ▷ coherentIso), coherentEndpoint_comp_whiskerRight,
      Category.assoc s, ← Category.assoc (lift _ _), hr₀]
    simp only [Category.assoc]
  · rw [← Category.assoc (lift _ _) (s ▷ coherentIso), coherentEndpoint_comp_whiskerRight,
      Category.assoc s, ← Category.assoc (lift _ _), hr₁, Category.id_comp, hs]
  · rw [← Category.assoc (lift _ _) (t ▷ coherentIso), coherentEndpoint_comp_whiskerRight,
      Category.assoc t, ← Category.assoc (lift _ _), hq₀]
    simp only [Category.assoc]
  · rw [← Category.assoc (lift _ _) (t ▷ coherentIso), coherentEndpoint_comp_whiskerRight,
      Category.assoc t, ← Category.assoc (lift _ _), hq₁, Category.id_comp, ht]

/-- Any choice of transport along an edge of a Kan fibration admits a
coherent homotopy inverse, obtained from target evaluation. -/
theorem exists_edgeTransport_coherentInverse_of_fibration {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p] (g : Δ[1] ⟶ Y)
    (s : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g)
    (hs : s ≫ edgeSectionEvaluation p g 1 = 𝟙 _) :
    let A := pullback p (stdSimplex.δ (1 : Fin 2) ≫ g)
    let B := pullback p (stdSimplex.δ (0 : Fin 2) ≫ g)
    let q := edgeSectionEvaluation p g 1
    let r := edgeSectionEvaluation p g 0
    ∃ (t : B ⟶ sectionSpace p g) (HA : A ⊗ coherentIso.{u} ⟶ A) (HB : B ⊗ coherentIso.{u} ⟶ B),
      t ≫ r = 𝟙 B ∧
      lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ HA = (s ≫ r) ≫ (t ≫ q) ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ HA = 𝟙 A ∧
      lift (𝟙 B) (SSet.const coherentIso.x₀) ≫ HB = (t ≫ q) ≫ (s ≫ r) ∧
      lift (𝟙 B) (SSet.const coherentIso.x₁) ≫ HB = 𝟙 B := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
  rw [kanFibrations_eq_left_inf_right] at hp
  exact exists_coherentTransportInverse_of_trivial_projections _ _
    (rlp_monomorphisms_edgeSectionEvaluation_source p hp.1 g)
    (rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations p hp.2 g) s hs

end LeanFormalizations.Quasicategories
