import test.WalkingIsoFirstAttachment

/-!
# The second attachment in the walking isomorphism

The range of the alternating tetrahedron is obtained from the range of
the alternating triangle by attaching along the zeroth 3-horn. The
triangular face opposite the initial vertex is the reverse inverse
triangle.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

local notation "δ" => SSet.stdSimplex.δ
local notation "σ" => SSet.stdSimplex.σ

private noncomputable abbrev walkingIsoData :=
  inverseTriangleAndTetrahedronOfCoherentIso (𝟙 SSet.coherentIso.{u})

noncomputable abbrev walkingIsoTetrahedron : (Δ[3] : SSet.{u}) ⟶ SSet.coherentIso :=
  walkingIsoData.tetrahedron

private abbrev walkingIsoAlternatingSimplex : SSet.coherentIso.{u} _⦋3⦌ :=
  ComposableArrows.mk₃ WalkingIso.iso.hom WalkingIso.iso.inv WalkingIso.iso.hom

noncomputable abbrev walkingIsoStageThree : SSet.coherentIso.{u}.Subcomplex :=
  SSet.Subcomplex.range walkingIsoTetrahedron

theorem walkingIsoTetrahedron_initial_face :
    δ 0 ≫ walkingIsoTetrahedron.{u} = SSet.yonedaEquiv.symm SSet.coherentIso.invHomId.simplex := by
  change δ 0 ≫ ((SSet.yonedaEquiv.symm walkingIsoAlternatingSimplex.{u} :
    (Δ[3] : SSet.{u}) ⟶ SSet.coherentIso) ≫ 𝟙 _) = _
  rw [Category.comp_id, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
  congr 1

theorem walkingIsoTetrahedron_old_faces :
    δ 1 ≫ walkingIsoTetrahedron.{u} = σ 0 ≫ walkingIsoEdge.{u} ∧
    δ 2 ≫ walkingIsoTetrahedron.{u} = σ 1 ≫ walkingIsoEdge.{u} ∧
    δ 3 ≫ walkingIsoTetrahedron.{u} = walkingIsoTriangle.{u} := by
  have h₁ : δ 1 ≫ walkingIsoTetrahedron.{u} = σ 0 ≫ (walkingIsoEdge ≫ 𝟙 _) :=
    walkingIsoData.tetrahedron_one
  have h₂ : δ 2 ≫ walkingIsoTetrahedron.{u} = σ 1 ≫ (walkingIsoEdge ≫ 𝟙 _) :=
    walkingIsoData.tetrahedron_two
  have h₃ : δ 3 ≫ walkingIsoTetrahedron.{u} = walkingIsoTriangle ≫ 𝟙 _ :=
    walkingIsoData.tetrahedron_three
  simpa only [Category.comp_id] using And.intro h₁ (And.intro h₂ h₃)

private theorem walkingIsoTetrahedron_color {d : ℕ} (x : (Δ[3] : SSet.{u}) _⦋d⦌)
    (j : Fin (d + 1)) :
    (Codiscrete.equivFun (walkingIsoTetrahedron.app _ x) j).down =
      decide ((x j).val % 2 = 1) := by
  change (Codiscrete.equivFun
    ((SSet.yonedaEquiv.symm walkingIsoAlternatingSimplex.{u} :
      (Δ[3] : SSet.{u}) ⟶ SSet.coherentIso).app _ x) j).down = _
  rw [SSet.yonedaEquiv_symm_app]
  change (Codiscrete.equivFun walkingIsoAlternatingSimplex.{u} (x j)).down = _
  generalize x j = i
  fin_cases i <;> rfl

private theorem walkingIsoStageTwo_le_stageThree :
    walkingIsoStageTwo.{u} ≤ walkingIsoStageThree.{u} := by
  intro d x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨(δ 3).app d a, congr($(walkingIsoTetrahedron_old_faces.{u}.2.2).app d a)⟩

private theorem walkingIsoOldFace_mem_stageTwo (j : Fin 4) (hj : j ≠ 0)
    {d : SimplexCategoryᵒᵖ} (x : (Δ[2] : SSet.{u}).obj d) :
    (δ j ≫ walkingIsoTetrahedron).app d x ∈ walkingIsoStageTwo.obj d := by
  have he : δ 2 ≫ walkingIsoTriangle.{u} = walkingIsoEdge := by
    rw [walkingIsoTriangle, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.homInvId.d₂]
  fin_cases j
  · exact (hj rfl).elim
  · have h : δ 1 ≫ walkingIsoTetrahedron.{u} = (σ 0 ≫ δ 2) ≫ walkingIsoTriangle := by
      rw [walkingIsoTetrahedron_old_faces.1, Category.assoc, he]
    exact ⟨(σ 0 ≫ δ 2).app d x, congr($(h.symm).app d x)⟩
  · have h : δ 2 ≫ walkingIsoTetrahedron.{u} = (σ 1 ≫ δ 2) ≫ walkingIsoTriangle := by
      rw [walkingIsoTetrahedron_old_faces.2.1, Category.assoc, he]
    exact ⟨(σ 1 ≫ δ 2).app d x, congr($(h.symm).app d x)⟩
  · exact ⟨x, congr($(walkingIsoTetrahedron_old_faces.{u}.2.2.symm).app d x)⟩

private theorem hitsPositiveVerticesOfNotMemHorn {d : ℕ} (x : (Δ[3] : SSet.{u}) _⦋d⦌)
    (h : x ∉ (Λ[3, (0 : Fin 4)] : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋d⦌))
    (j : Fin 4) (hj : j ≠ 0) : j ∈ Set.range x := by
  by_contra h'
  exact h ((SSet.mem_horn_iff_notMem_range x 0).2 ⟨j, hj, h'⟩)

private theorem walkingIsoTetrahedron_mem_stageTwo_iff {d : ℕ}
    (x : (Δ[3] : SSet.{u}) _⦋d⦌) :
    walkingIsoTetrahedron.app _ x ∈ walkingIsoStageTwo.obj (op ⦋d⦌) ↔
      x ∈ (Λ[3, (0 : Fin 4)] : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋d⦌) := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra hx
    obtain ⟨i, hi⟩ := hitsPositiveVerticesOfNotMemHorn x hx 1 (by decide)
    obtain ⟨j, hj⟩ := hitsPositiveVerticesOfNotMemHorn x hx 2 (by decide)
    obtain ⟨k, hk⟩ := hitsPositiveVerticesOfNotMemHorn x hx 3 (by decide)
    have h₁ : i ≤ j := le_of_not_ge (fun h =>
      (by decide : ¬ (2 : Fin 4) ≤ 1) (hj ▸ hi ▸ SSet.stdSimplex.monotone_apply x h))
    have h₂ : j ≤ k := le_of_not_ge (fun h =>
      (by decide : ¬ (3 : Fin 4) ≤ 2) (hk ▸ hj ▸ SSet.stdSimplex.monotone_apply x h))
    have colors (l : Fin (d + 1)) : y l = 1 ↔ (x l).val % 2 = 1 := by
      have he := congrArg (fun z => (Codiscrete.equivFun z l).down) hy
      simpa only [walkingIsoTriangle_color, walkingIsoTetrahedron_color, decide_eq_decide] using he
    have hy₁ : y i = 1 := (colors i).2 (by rw [hi]; decide)
    have hy₃ : y k = 1 := (colors k).2 (by rw [hk]; decide)
    have hy₂ : y j = 1 := le_antisymm
      (hy₃ ▸ SSet.stdSimplex.monotone_apply y h₂) (hy₁ ▸ SSet.stdSimplex.monotone_apply y h₁)
    have hWrong := (colors j).1 hy₂
    rw [hj] at hWrong
    exact (by decide : ¬ (2 : Fin 4).val % 2 = 1) hWrong
  · intro hx
    obtain ⟨j, hj, hmiss⟩ := (SSet.mem_horn_iff_notMem_range x 0).1 hx
    let f := SSet.stdSimplex.objEquiv x
    let y : (Δ[2] : SSet.{u}) _⦋d⦌ :=
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.factor_δ f j)
    have hfac : (δ j).app _ y = x := by
      apply SSet.stdSimplex.objEquiv.injective
      change SimplexCategory.factor_δ f j ≫ SimplexCategory.δ j = f
      exact SimplexCategory.factor_δ_spec f j (fun i hi => hmiss ⟨i, hi⟩)
    have hm := walkingIsoOldFace_mem_stageTwo j hj y
    change walkingIsoTetrahedron.app _ ((δ j).app _ y) ∈ walkingIsoStageTwo.obj _
      at hm
    rwa [hfac] at hm

theorem walkingIsoStageTwo_preimage_tetrahedron :
    walkingIsoStageTwo.preimage walkingIsoTetrahedron = Λ[3, (0 : Fin 4)] := by
  ext ⟨⟨d⟩⟩ x
  exact walkingIsoTetrahedron_mem_stageTwo_iff x

private theorem walkingIsoTetrahedron_app_injective_off_horn {d : ℕ}
    (x y : (Δ[3] : SSet.{u}) _⦋d⦌)
    (hx : x ∉ (Λ[3, (0 : Fin 4)] : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋d⦌))
    (h : walkingIsoTetrahedron.app _ x = walkingIsoTetrahedron.app _ y) : x = y := by
  have colors (l : Fin (d + 1)) : (x l).val % 2 = 1 ↔ (y l).val % 2 = 1 := by
    have he := congrArg (fun z => (Codiscrete.equivFun z l).down) h
    simpa only [walkingIsoTetrahedron_color, decide_eq_decide] using he
  obtain ⟨i, hi⟩ := hitsPositiveVerticesOfNotMemHorn x hx 1 (by decide)
  obtain ⟨j, hj⟩ := hitsPositiveVerticesOfNotMemHorn x hx 2 (by decide)
  obtain ⟨k, hk⟩ := hitsPositiveVerticesOfNotMemHorn x hx 3 (by decide)
  have h₁ : i ≤ j := le_of_not_ge (fun h =>
    (by decide : ¬ (2 : Fin 4) ≤ 1) (hj ▸ hi ▸ SSet.stdSimplex.monotone_apply x h))
  have h₂ : j ≤ k := le_of_not_ge (fun h =>
    (by decide : ¬ (3 : Fin 4) ≤ 2) (hk ▸ hj ▸ SSet.stdSimplex.monotone_apply x h))
  have hyOdd₁ := (colors i).1 (by rw [hi]; decide)
  have hyEven₂ : (y j).val % 2 ≠ 1 := fun he =>
    (by decide : ¬ (2 : Fin 4).val % 2 = 1) (hj ▸ (colors j).2 he)
  have hyOdd₃ := (colors k).1 (by rw [hk]; decide)
  have hyle₁ := SSet.stdSimplex.monotone_apply y h₁
  have hyle₂ := SSet.stdSimplex.monotone_apply y h₂
  change (y i).val ≤ (y j).val at hyle₁
  change (y j).val ≤ (y k).val at hyle₂
  have hykBound := (y k).isLt
  have hyi : y i = 1 := Fin.ext (by
    change (y i).val = 1
    omega)
  have hyj : y j = 2 := Fin.ext (by
    change (y j).val = 2
    omega)
  apply SSet.stdSimplex.ext
  intro l
  have hm := colors l
  apply Fin.ext
  by_cases hli : l ≤ i
  · have bx : x l ≤ 1 := hi ▸ SSet.stdSimplex.monotone_apply x hli
    have by' : y l ≤ 1 := hyi ▸ SSet.stdSimplex.monotone_apply y hli
    change (x l).val ≤ 1 at bx
    change (y l).val ≤ 1 at by'
    omega
  · have hil := le_of_not_ge hli
    by_cases hlj : l ≤ j
    · have bx : 1 ≤ x l := hi ▸ SSet.stdSimplex.monotone_apply x hil
      have by' : 1 ≤ y l := hyi ▸ SSet.stdSimplex.monotone_apply y hil
      have cx : x l ≤ 2 := hj ▸ SSet.stdSimplex.monotone_apply x hlj
      have cy : y l ≤ 2 := hyj ▸ SSet.stdSimplex.monotone_apply y hlj
      change 1 ≤ (x l).val at bx
      change 1 ≤ (y l).val at by'
      change (x l).val ≤ 2 at cx
      change (y l).val ≤ 2 at cy
      omega
    · have hjl := le_of_not_ge hlj
      have bx : 2 ≤ x l := hj ▸ SSet.stdSimplex.monotone_apply x hjl
      have by' : 2 ≤ y l := hyj ▸ SSet.stdSimplex.monotone_apply y hjl
      change 2 ≤ (x l).val at bx
      change 2 ≤ (y l).val at by'
      have cx := (x l).isLt
      have cy := (y l).isLt
      omega

noncomputable abbrev walkingIsoStageTwoInclusion :
    walkingIsoStageTwo.{u}.toSSet ⟶ walkingIsoStageThree.{u}.toSSet :=
  SSet.Subcomplex.homOfLE walkingIsoStageTwo_le_stageThree

noncomputable def walkingIsoHornToStageTwo :
    (Λ[3, (0 : Fin 4)] : SSet.{u}) ⟶ walkingIsoStageTwo.{u}.toSSet :=
  rangeAttachmentToStage walkingIsoStageTwo walkingIsoTetrahedron _
    walkingIsoStageTwo_preimage_tetrahedron

/-- The second stage inclusion is a pushout of the zeroth 3-horn. -/
theorem walkingIsoSecondAttachment :
    IsPushout walkingIsoHornToStageTwo.{u} Λ[3, (0 : Fin 4)].ι walkingIsoStageTwoInclusion
      (SSet.Subcomplex.toRange walkingIsoTetrahedron) := by
  apply rangeAttachment_isPushout
  intro d
  obtain ⟨⟨d⟩⟩ := d
  intro x hx y _ h
  exact walkingIsoTetrahedron_app_injective_off_horn x y hx h

theorem walkingIsoStageTwoInclusion_anodyne :
    SSet.anodyneExtensions walkingIsoStageTwoInclusion.{u} :=
  MorphismProperty.of_isPushout walkingIsoSecondAttachment
    (SSet.anodyneExtensions.horn_ι (n := 3) (0 : Fin 4))

theorem walkingIsoSecondAttachment_liftsLeftFibrations {X D : SSet.{u}} (p : X ⟶ D)
    (h : LeftFibrationLifting p) : HasLiftingProperty walkingIsoStageTwoInclusion p :=
  let := h 2 0 (by decide)
  walkingIsoSecondAttachment.hasLiftingProperty p

/-- For any target, extending from the second to the third stage is exactly
the outer-horn filling problem given by the restriction to the attaching horn. -/
theorem walkingIsoSecondAttachment_extension_iff {X : SSet.{u}}
    (f : walkingIsoStageTwo.{u}.toSSet ⟶ X) :
    (∃ g : walkingIsoStageThree.{u}.toSSet ⟶ X, walkingIsoStageTwoInclusion ≫ g = f) ↔
      ∃ T : (Δ[3] : SSet.{u}) ⟶ X, Λ[3, (0 : Fin 4)].ι ≫ T = walkingIsoHornToStageTwo ≫ f := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨SSet.Subcomplex.toRange walkingIsoTetrahedron ≫ g, ?_⟩
    rw [← Category.assoc, ← walkingIsoSecondAttachment.w, Category.assoc, hg]
  · rintro ⟨T, hT⟩
    exact ⟨walkingIsoSecondAttachment.desc f T hT.symm, walkingIsoSecondAttachment.inl_desc ..⟩

noncomputable abbrev walkingIsoStageTwoEdge :
    (Δ[1] : SSet.{u}) ⟶ walkingIsoStageTwo.{u}.toSSet :=
  δ 2 ≫ SSet.Subcomplex.toRange walkingIsoTriangle

theorem walkingIsoHornToStageTwo_faces :
    SSet.horn.ι 0 1 (by decide) ≫ walkingIsoHornToStageTwo.{u} =
      σ 0 ≫ walkingIsoStageTwoEdge ∧
    SSet.horn.ι 0 2 (by decide) ≫ walkingIsoHornToStageTwo.{u} =
      σ 1 ≫ walkingIsoStageTwoEdge ∧
    SSet.horn.ι 0 3 (by decide) ≫ walkingIsoHornToStageTwo.{u} =
      SSet.Subcomplex.toRange walkingIsoTriangle := by
  have ht : walkingIsoHornToStageTwo.{u} ≫ walkingIsoStageTwo.ι =
      Λ[3, (0 : Fin 4)].ι ≫ walkingIsoTetrahedron :=
    rangeAttachmentToStage_ι _ _ _ _
  have he : δ 2 ≫ walkingIsoTriangle.{u} = walkingIsoEdge := by
    rw [walkingIsoTriangle, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.coherentIso.homInvId.d₂]
  refine ⟨?_, ?_, ?_⟩ <;> apply (cancel_mono walkingIsoStageTwo.ι).1 <;>
    simp only [Category.assoc, ht, SSet.horn.ι_ι_assoc, SSet.Subcomplex.toRange_ι,
      walkingIsoStageTwoEdge, he, walkingIsoTetrahedron_old_faces.1,
      walkingIsoTetrahedron_old_faces.2.1, walkingIsoTetrahedron_old_faces.2.2]

/-- The exact three faces needed to extend an arbitrary second-stage map. -/
theorem walkingIsoSecondAttachment_extension_iff_faces {X : SSet.{u}}
    (f : walkingIsoStageTwo.{u}.toSSet ⟶ X) :
    (∃ g : walkingIsoStageThree.{u}.toSSet ⟶ X, walkingIsoStageTwoInclusion ≫ g = f) ↔
      ∃ T : (Δ[3] : SSet.{u}) ⟶ X,
        δ 1 ≫ T = σ 0 ≫ walkingIsoStageTwoEdge ≫ f ∧
        δ 2 ≫ T = σ 1 ≫ walkingIsoStageTwoEdge ≫ f ∧
        δ 3 ≫ T = SSet.Subcomplex.toRange walkingIsoTriangle ≫ f := by
  rw [walkingIsoSecondAttachment_extension_iff]
  obtain ⟨h₁, h₂, h₃⟩ := walkingIsoHornToStageTwo_faces.{u}
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨T, ?_, ?_, ?_⟩
    · rw [← SSet.horn.ι_ι_assoc 0 1 (by decide), hT, ← Category.assoc, h₁, Category.assoc]
    · rw [← SSet.horn.ι_ι_assoc 0 2 (by decide), hT, ← Category.assoc, h₂, Category.assoc]
    · rw [← SSet.horn.ι_ι_assoc 0 3 (by decide), hT, ← Category.assoc, h₃]
  · rintro ⟨T, hT₁, hT₂, hT₃⟩
    refine ⟨T, SSet.horn.hom_ext' (fun j hj => ?_)⟩
    rw [SSet.horn.ι_ι_assoc, ← Category.assoc]
    fin_cases j
    · exact (hj rfl).elim
    · change δ 1 ≫ T = (SSet.horn.ι 0 1 hj ≫ walkingIsoHornToStageTwo) ≫ f
      rw [h₁, Category.assoc, hT₁]
    · change δ 2 ≫ T = (SSet.horn.ι 0 2 hj ≫ walkingIsoHornToStageTwo) ≫ f
      rw [h₂, Category.assoc, hT₂]
    · change δ 3 ≫ T = (SSet.horn.ι 0 3 hj ≫ walkingIsoHornToStageTwo) ≫ f
      rw [h₃, hT₃]

/-- The omitted face is the new inverse triangle, outside the previous stage. -/
theorem walkingIsoInitialFace_notMemStageTwo :
    SSet.coherentIso.invHomId.{u}.simplex ∉ walkingIsoStageTwo.{u}.obj (op ⦋2⦌) := by
  intro h
  let a : (Δ[2] : SSet.{u}) _⦋2⦌ := SSet.yonedaEquiv (𝟙 _)
  let x := (δ (0 : Fin 4)).app (op ⦋2⦌) a
  have hx : walkingIsoTetrahedron.app _ x = SSet.coherentIso.invHomId.simplex := by
    change (δ 0 ≫ walkingIsoTetrahedron).app (op ⦋2⦌) a = _
    rw [walkingIsoTetrahedron_initial_face, SSet.yonedaEquiv_symm_app_id]
  have hm := (walkingIsoTetrahedron_mem_stageTwo_iff x).1 (hx.symm ▸ h)
  obtain ⟨j, hj, hn⟩ := (SSet.mem_horn_iff_notMem_range x 0).1 hm
  fin_cases j
  · exact hj rfl
  · exact hn ⟨0, rfl⟩
  · exact hn ⟨1, rfl⟩
  · exact hn ⟨2, rfl⟩

/-- The alternating 3-simplex starting at the forward source is also new. -/
theorem walkingIsoTetrahedron_notMemStageTwo :
    SSet.yonedaEquiv walkingIsoTetrahedron.{u} ∉ walkingIsoStageTwo.{u}.obj (op ⦋3⦌) := by
  intro h
  let x : (Δ[3] : SSet.{u}) _⦋3⦌ := SSet.yonedaEquiv (𝟙 _)
  have hx : walkingIsoTetrahedron.app _ x = SSet.yonedaEquiv walkingIsoTetrahedron := by
    change walkingIsoTetrahedron.app (op ⦋3⦌) (SSet.yonedaEquiv (𝟙 _)) = _
    rw [← SSet.yonedaEquiv_symm_app_id (SSet.yonedaEquiv walkingIsoTetrahedron),
      Equiv.symm_apply_apply]
  have hm := (walkingIsoTetrahedron_mem_stageTwo_iff x).1 (hx.symm ▸ h)
  obtain ⟨j, _, hn⟩ := (SSet.mem_horn_iff_notMem_range x 0).1 hm
  exact hn ⟨j, rfl⟩

#print axioms walkingIsoInitialFace_notMemStageTwo
#print axioms walkingIsoTetrahedron_notMemStageTwo
#print axioms walkingIsoSecondAttachment
#print axioms walkingIsoSecondAttachment_extension_iff_faces
#print axioms walkingIsoStageTwoInclusion_anodyne
#print axioms walkingIsoSecondAttachment_liftsLeftFibrations
#print axioms walkingIsoSecondAttachment_extension_iff
#print axioms walkingIsoTetrahedron_initial_face
#print axioms walkingIsoStageTwo_preimage_tetrahedron

end HCF.RelativeSectionRestriction
