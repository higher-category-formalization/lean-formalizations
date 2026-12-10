import test.CoherentInitialEdgeThreeHorn

/-!
# The first horn attachment in the walking isomorphism

The range of the forward edge is the first stage. The range of the
inverse triangle is the next stage. The first attachment is a pushout
of the zeroth 2-horn.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.Limits Opposite
open SSet (yonedaEquiv)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

local notation "δ" => SSet.stdSimplex.δ

noncomputable abbrev walkingIsoEdge : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

noncomputable abbrev walkingIsoTriangle : (Δ[2] : SSet.{u}) ⟶ SSet.coherentIso :=
  SSet.yonedaEquiv.symm SSet.coherentIso.homInvId.simplex

noncomputable abbrev walkingIsoStageOne : SSet.coherentIso.{u}.Subcomplex :=
  SSet.Subcomplex.range walkingIsoEdge

noncomputable abbrev walkingIsoStageTwo : SSet.coherentIso.{u}.Subcomplex :=
  SSet.Subcomplex.range walkingIsoTriangle

private theorem walkingIsoEdge_color {d : ℕ} (x : (Δ[1] : SSet.{u}) _⦋d⦌)
    (j : Fin (d + 1)) :
    (Codiscrete.equivFun (walkingIsoEdge.app _ x) j).down = decide (x j = 1) := by
  rw [SSet.yonedaEquiv_symm_app]
  change (Codiscrete.equivFun SSet.coherentIso.hom.edge (x j)).down = decide (x j = 1)
  generalize x j = i
  fin_cases i <;> rfl

/-- In the alternating triangle, the middle vertex is the unique vertex of color true. -/
theorem walkingIsoTriangle_color {d : ℕ} (x : (Δ[2] : SSet.{u}) _⦋d⦌)
    (j : Fin (d + 1)) :
    (Codiscrete.equivFun (walkingIsoTriangle.app _ x) j).down = decide (x j = 1) := by
  rw [SSet.yonedaEquiv_symm_app]
  change (Codiscrete.equivFun SSet.coherentIso.homInvId.simplex (x j)).down = decide (x j = 1)
  generalize x j = i
  fin_cases i <;> rfl

private theorem walkingIsoTriangle_mem_stageOne_iff {d : ℕ}
    (x : (Δ[2] : SSet.{u}) _⦋d⦌) :
    walkingIsoTriangle.app _ x ∈ walkingIsoStageOne.obj (op ⦋d⦌) ↔
      x ∈ (Λ[2, (0 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) := by
  rw [SSet.mem_horn_iff_notMem_range]
  change (∃ y : (Δ[1] : SSet.{u}) _⦋d⦌,
      walkingIsoEdge.app _ y = walkingIsoTriangle.app _ x) ↔ _
  constructor
  · rintro ⟨y, hy⟩
    by_cases h₁ : (1 : Fin 3) ∈ Set.range x
    · refine ⟨2, by decide, ?_⟩
      rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := h₁
      have hjk : j ≤ k := le_of_not_ge (fun h =>
        (by decide : ¬ (2 : Fin 3) ≤ 1) (hk ▸ hj ▸ SSet.stdSimplex.monotone_apply x h))
      have colors (i : Fin (d + 1)) : y i = 1 ↔ x i = 1 := by
        have h := congrArg (fun z => (Codiscrete.equivFun z i).down) hy
        simpa only [walkingIsoEdge_color, walkingIsoTriangle_color, decide_eq_decide] using h
      have hyj : y j = 1 := (colors j).2 hj
      have hyk : y k = 1 := le_antisymm (Fin.le_last _)
        (hyj ▸ SSet.stdSimplex.monotone_apply y hjk)
      exact (by decide : (2 : Fin 3) ≠ 1) (hk.symm.trans ((colors k).1 hyk))
    · exact ⟨1, by decide, h₁⟩
  · rintro ⟨j, hj, hmiss⟩
    fin_cases j
    · exact (hj rfl).elim
    · let y := SSet.stdSimplex.const.{u} 1 0 (op ⦋d⦌)
      refine ⟨y, (Codiscrete.equivFun (X := ULift.{u} Bool)).injective ?_⟩
      funext i
      apply ULift.ext
      rw [walkingIsoEdge_color, walkingIsoTriangle_color]
      have hi : x i ≠ 1 := fun hi => hmiss ⟨i, hi⟩
      have hy : y i = 0 := rfl
      simp [hi, hy]
    · let y : (Δ[1] : SSet.{u}) _⦋d⦌ := SSet.stdSimplex.objMk
        ⟨fun i => (x i).castLT (by
          have hi : x i ≠ 2 := fun hi => hmiss ⟨i, hi⟩
          have hval : (x i).val ≠ 2 := fun h => hi (Fin.ext h)
          have hlt := (x i).isLt
          change (x i).val < 2
          omega), fun i j h => SSet.stdSimplex.monotone_apply x h⟩
      refine ⟨y, (Codiscrete.equivFun (X := ULift.{u} Bool)).injective ?_⟩
      funext i
      apply ULift.ext
      rw [walkingIsoEdge_color, walkingIsoTriangle_color]
      apply decide_eq_decide.mpr
      simp only [y, SSet.stdSimplex.objMk_apply, Fin.ext_iff]
      rfl

theorem walkingIsoStageOne_preimage_triangle :
    walkingIsoStageOne.preimage walkingIsoTriangle = Λ[2, (0 : Fin 3)] := by
  ext ⟨⟨d⟩⟩ x
  exact walkingIsoTriangle_mem_stageOne_iff x

private theorem walkingIsoTriangle_app_injective_off_horn {d : ℕ}
    (x y : (Δ[2] : SSet.{u}) _⦋d⦌)
    (hx : x ∉ (Λ[2, (0 : Fin 3)] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋d⦌))
    (h : walkingIsoTriangle.app _ x = walkingIsoTriangle.app _ y) : x = y := by
  have h₁ : (1 : Fin 3) ∈ Set.range x := by
    by_contra hn
    exact hx ((SSet.mem_horn_iff_notMem_range x 0).2 ⟨1, by decide, hn⟩)
  obtain ⟨k, hk⟩ := h₁
  have colors (i : Fin (d + 1)) : x i = 1 ↔ y i = 1 := by
    have h' := congrArg (fun z => (Codiscrete.equivFun z i).down) h
    simpa only [walkingIsoTriangle_color, decide_eq_decide] using h'
  have hyk := (colors k).1 hk
  apply SSet.stdSimplex.ext
  intro i
  by_cases hxi : x i = 1
  · exact hxi.trans ((colors i).1 hxi).symm
  have hyi : y i ≠ 1 := fun h => hxi ((colors i).2 h)
  rcases le_total i k with hi | hi
  · have hxle : x i ≤ 1 := hk ▸ SSet.stdSimplex.monotone_apply x hi
    have hyle : y i ≤ 1 := hyk ▸ SSet.stdSimplex.monotone_apply y hi
    change (x i).val ≤ 1 at hxle
    change (y i).val ≤ 1 at hyle
    have hxne : (x i).val ≠ 1 := fun h => hxi (Fin.ext h)
    have hyne : (y i).val ≠ 1 := fun h => hyi (Fin.ext h)
    apply Fin.ext
    omega
  · have hxge : 1 ≤ x i := hk ▸ SSet.stdSimplex.monotone_apply x hi
    have hyge : 1 ≤ y i := hyk ▸ SSet.stdSimplex.monotone_apply y hi
    change 1 ≤ (x i).val at hxge
    change 1 ≤ (y i).val at hyge
    have hxne : (x i).val ≠ 1 := fun h => hxi (Fin.ext h)
    have hyne : (y i).val ≠ 1 := fun h => hyi (Fin.ext h)
    have hxlt := (x i).isLt
    have hylt := (y i).isLt
    apply Fin.ext
    omega

private theorem walkingIsoTriangle_last_face :
    δ 2 ≫ walkingIsoTriangle.{u} = walkingIsoEdge.{u} := by
  rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.homInvId.d₂]

private theorem walkingIsoStageOne_le_stageTwo :
    walkingIsoStageOne.{u} ≤ walkingIsoStageTwo.{u} := by
  intro d x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨(δ 2).app d a, congr($(walkingIsoTriangle_last_face.{u}).app d a)⟩

noncomputable abbrev walkingIsoStageOneInclusion :
    walkingIsoStageOne.{u}.toSSet ⟶ walkingIsoStageTwo.{u}.toSSet :=
  SSet.Subcomplex.homOfLE walkingIsoStageOne_le_stageTwo

/-- Restrict a simplex map to the preimage of a stage, identified with the attaching subcomplex. -/
noncomputable def rangeAttachmentToStage {X Y : SSet.{u}} (A : Y.Subcomplex) (f : X ⟶ Y)
    (B : X.Subcomplex) (h : A.preimage f = B) : B.toSSet ⟶ A.toSSet :=
  (SSet.Subcomplex.eqToIso h).inv ≫ A.fromPreimage f

@[reassoc]
theorem rangeAttachmentToStage_ι {X Y : SSet.{u}} (A : Y.Subcomplex) (f : X ⟶ Y)
    (B : X.Subcomplex) (h : A.preimage f = B) :
    rangeAttachmentToStage A f B h ≫ A.ι = B.ι ≫ f := by
  rw [rangeAttachmentToStage, Category.assoc, SSet.Subcomplex.fromPreimage_ι, ← Category.assoc]
  cases h
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- A subcomplex of the range is obtained by attaching along its preimage
when the map is injective outside that preimage in every simplicial degree. -/
theorem rangeAttachment_isPushout {X Y : SSet.{u}} (A : Y.Subcomplex) (f : X ⟶ Y)
    (B : X.Subcomplex) (h : A.preimage f = B)
    (hRange : A ≤ SSet.Subcomplex.range f)
    (hInj : ∀ d, Set.InjOn (f.app d) (B.obj d)ᶜ) :
    IsPushout (rangeAttachmentToStage A f B h) B.ι (SSet.Subcomplex.homOfLE hRange)
      (SSet.Subcomplex.toRange f) := by
  have w : rangeAttachmentToStage A f B h ≫ SSet.Subcomplex.homOfLE hRange =
      B.ι ≫ SSet.Subcomplex.toRange f := by
    apply (cancel_mono (SSet.Subcomplex.range f).ι).1
    simpa only [Category.assoc, SSet.Subcomplex.homOfLE_ι, SSet.Subcomplex.toRange_ι]
      using rangeAttachmentToStage_ι A f B h
  refine { w := w, isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun d => ?_)⟩ }
  refine (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · refine (Types.isPullback_iff _ _ _ _).2 ⟨congr($(w).app d), ?_, ?_⟩
    · rintro x y ⟨_, he⟩
      exact Subtype.ext he
    · intro x y he
      have hv : x.val = f.app d y := congrArg Subtype.val he
      have hm : y ∈ B.obj d := h ▸ (hv ▸ x.property : f.app d y ∈ A.obj d)
      exact ⟨⟨y, hm⟩, Subtype.ext hv.symm, rfl⟩
  · ext x
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_univ, iff_true]
    right
    obtain ⟨y, hy⟩ := x.property
    exact ⟨y, Subtype.ext hy⟩
  · intro x y hx hy he
    exact hInj d (fun hm => hx ⟨⟨x, hm⟩, rfl⟩) (fun hm => hy ⟨⟨y, hm⟩, rfl⟩)
      (congrArg Subtype.val he)

noncomputable def walkingIsoHornToStageOne :
    (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ walkingIsoStageOne.{u}.toSSet :=
  rangeAttachmentToStage walkingIsoStageOne walkingIsoTriangle _
    walkingIsoStageOne_preimage_triangle

private theorem walkingIsoHornToStageOne_comm :
    walkingIsoHornToStageOne.{u} ≫ walkingIsoStageOne.ι = Λ[2, (0 : Fin 3)].ι ≫ walkingIsoTriangle :=
  rangeAttachmentToStage_ι _ _ _ _

/-- The first stage inclusion is a pushout of the zeroth 2-horn. -/
theorem walkingIsoFirstAttachment :
    IsPushout walkingIsoHornToStageOne.{u} Λ[2, (0 : Fin 3)].ι walkingIsoStageOneInclusion
      (SSet.Subcomplex.toRange walkingIsoTriangle) := by
  apply rangeAttachment_isPushout
  intro d
  obtain ⟨⟨d⟩⟩ := d
  intro x hx y _ h
  exact walkingIsoTriangle_app_injective_off_horn x y hx h

/-- The attachment is anodyne for the all-horn lifting class. -/
theorem walkingIsoStageOneInclusion_anodyne :
    SSet.anodyneExtensions walkingIsoStageOneInclusion.{u} :=
  MorphismProperty.of_isPushout walkingIsoFirstAttachment
    (SSet.anodyneExtensions.horn_ι (n := 2) (0 : Fin 3))

/-- Only the zeroth 2-horn lift is required to lift this attachment. -/
theorem walkingIsoFirstAttachment_lifts {X D : SSet.{u}} (p : X ⟶ D)
    (h : HasLiftingProperty Λ[2, (0 : Fin 3)].ι p) :
    HasLiftingProperty walkingIsoStageOneInclusion p :=
  walkingIsoFirstAttachment.hasLiftingProperty p

theorem walkingIsoFirstAttachment_liftsLeftFibrations {X D : SSet.{u}} (p : X ⟶ D)
    (h : LeftFibrationLifting p) : HasLiftingProperty walkingIsoStageOneInclusion p :=
  walkingIsoFirstAttachment_lifts p (h 1 0 (by decide))

private theorem walkingIsoEdge_mono : Mono walkingIsoEdge.{u} := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨d⟩⟩
  rw [mono_iff_injective]
  intro x y h
  apply SSet.stdSimplex.ext
  intro i
  have hc := congrArg (fun z => (Codiscrete.equivFun z i).down) h
  have hxy : x i = 1 ↔ y i = 1 := by simpa only [walkingIsoEdge_color, decide_eq_decide] using hc
  apply Fin.ext
  have hxy' : (x i).val = 1 ↔ (y i).val = 1 := by simpa only [Fin.ext_iff, Fin.val_one] using hxy
  have hx := (x i).isLt
  have hy := (y i).isLt
  omega

local notation "σ" => SSet.stdSimplex.σ

private theorem walkingIsoTriangle_middle_face :
    δ 1 ≫ walkingIsoTriangle.{u} = σ 0 ≫ δ 1 ≫ walkingIsoEdge.{u} := by
  rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.homInvId.d₁, SSet.Edge.id_edge,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.hom.src_eq,
    SSet.stdSimplex.σ_comp_yonedaEquiv_symm]

private theorem firstAttachment_edge_toRange :
    SSet.horn₂₀.ι₀₁ ≫ walkingIsoHornToStageOne.{u} = SSet.Subcomplex.toRange walkingIsoEdge := by
  apply (cancel_mono walkingIsoStageOne.ι).1
  rw [Category.assoc, walkingIsoHornToStageOne_comm, SSet.horn.ι_ι_assoc,
    SSet.Subcomplex.toRange_ι, walkingIsoTriangle_last_face]

private theorem firstAttachment_diagonal_toRange :
    SSet.horn₂₀.ι₀₂ ≫ walkingIsoHornToStageOne.{u} =
      σ 0 ≫ δ 1 ≫ SSet.Subcomplex.toRange walkingIsoEdge := by
  apply (cancel_mono walkingIsoStageOne.ι).1
  simp only [Category.assoc, walkingIsoHornToStageOne_comm, SSet.horn.ι_ι_assoc,
    SSet.Subcomplex.toRange_ι, walkingIsoTriangle_middle_face]

/-- An explicit inverse triangle for an edge extends it to the second stage. -/
theorem edgeExtendsToWalkingIsoStageTwo {X : SSet.{u}} {x y : X _⦋0⦌}
    (e : SSet.Edge x y) {r : SSet.Edge y x} (triangle : SSet.Edge.CompStruct e r (.id x)) :
    ∃ g : walkingIsoStageTwo.{u}.toSSet ⟶ X,
      SSet.Subcomplex.toRange walkingIsoEdge ≫ walkingIsoStageOneInclusion ≫ g =
        SSet.yonedaEquiv.symm e.edge := by
  let : Mono walkingIsoEdge.{u} := walkingIsoEdge_mono
  let a := asIso (SSet.Subcomplex.toRange walkingIsoEdge.{u})
  let f : walkingIsoStageOne.{u}.toSSet ⟶ X := a.inv ≫ SSet.yonedaEquiv.symm e.edge
  have hf : SSet.Subcomplex.toRange walkingIsoEdge ≫ f = SSet.yonedaEquiv.symm e.edge :=
    a.hom_inv_id_assoc _
  let T : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm triangle.simplex
  have hT₂ : δ 2 ≫ T = SSet.yonedaEquiv.symm e.edge := by
    change δ 2 ≫ SSet.yonedaEquiv.symm triangle.simplex = _
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.Edge.CompStruct.d₂]
  have hT₁ : δ 1 ≫ T = σ 0 ≫ δ 1 ≫ SSet.yonedaEquiv.symm e.edge := by
    change δ 1 ≫ SSet.yonedaEquiv.symm triangle.simplex = _
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.Edge.CompStruct.d₁, SSet.Edge.id_edge,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.stdSimplex.σ_comp_yonedaEquiv_symm]
  have hw : walkingIsoHornToStageOne ≫ f = Λ[2, (0 : Fin 3)].ι ≫ T := by
    apply SSet.horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, firstAttachment_edge_toRange, hf, SSet.horn.ι_ι_assoc, hT₂]
    · rw [← Category.assoc, firstAttachment_diagonal_toRange]
      simp only [Category.assoc, hf, SSet.horn.ι_ι_assoc, hT₁]
  refine ⟨walkingIsoFirstAttachment.desc f T hw, ?_⟩
  rw [walkingIsoFirstAttachment.inl_desc, hf]

#print axioms walkingIsoFirstAttachment
#print axioms walkingIsoStageOneInclusion_anodyne
#print axioms walkingIsoFirstAttachment_liftsLeftFibrations
#print axioms edgeExtendsToWalkingIsoStageTwo
#print axioms walkingIsoStageOne_preimage_triangle
#print axioms walkingIsoTriangle_app_injective_off_horn

end HCF.RelativeSectionRestriction
