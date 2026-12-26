module

public import Mathlib.Topology.CWComplex.Abstract.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import LeanFormalizations.Topology.PathCoverCompression
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Topology of actual disk attachments

The old space in a disk attachment has an open collar. Each new cell has an open interior
that is disjoint from the other interiors and meets the collar in an annulus.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Set TopCat Topology
open scoped TopCat unitInterval

universe u

namespace DiskAttachment

noncomputable section

variable {X Z : TopCat.{u}} {f : X ⟶ Z} {n : ℕ}
  (c : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell n) f)

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev coord {n : ℕ} (x : 𝔻 n) : Coordinates n := x.down.val

private theorem norm_le_one {n : ℕ} (x : 𝔻 n) : ‖coord x‖ ≤ 1 := by
  have h : dist (coord x) 0 ≤ 1 := x.down.property
  rwa [dist_zero_right] at h

private theorem boundary_norm {n : ℕ} (x : ∂𝔻 n) : ‖coord (diskBoundaryInclusion n x)‖ = 1 := by
  have h : dist (coord (diskBoundaryInclusion n x)) 0 = 1 := x.down.property
  rwa [dist_zero_right] at h

private def boundaryOf {n : ℕ} (x : 𝔻 n) (hx : ‖coord x‖ = 1) : ∂𝔻 n :=
  ULift.up ⟨coord x, by simpa [Metric.mem_sphere, dist_zero_right] using hx⟩

private theorem boundaryOf_inclusion {n : ℕ} (x : 𝔻 n) (hx : ‖coord x‖ = 1) :
    diskBoundaryInclusion n (boundaryOf x hx) = x := rfl

private theorem coord_continuous (n : ℕ) : Continuous (coord (n := n)) :=
  continuous_subtype_val.comp continuous_uliftDown

private abbrev Boundaries := TopCat.of (Σ _ : c.ι, (∂𝔻 n : TopCat.{u}))

private abbrev Disks := TopCat.of (Σ _ : c.ι, (𝔻 n : TopCat.{u}))

private def boundaryIso : Boundaries c ≅ c.cofan₁.pt :=
  (TopCat.sigmaCofanIsColimit _).coconePointUniqueUpToIso c.isColimit₁

private def diskIso : Disks c ≅ c.cofan₂.pt :=
  (TopCat.sigmaCofanIsColimit _).coconePointUniqueUpToIso c.isColimit₂

private theorem boundaryIso_apply (i : c.ι) (x : ∂𝔻 n) :
    (boundaryIso c).hom ⟨i, x⟩ = c.cofan₁.inj i x :=
  ConcreteCategory.congr_hom
    ((TopCat.sigmaCofanIsColimit _).comp_coconePointUniqueUpToIso_hom c.isColimit₁ ⟨i⟩) x

private theorem diskIso_apply (i : c.ι) (x : 𝔻 n) : (diskIso c).hom ⟨i, x⟩ = c.cofan₂.inj i x :=
  ConcreteCategory.congr_hom
    ((TopCat.sigmaCofanIsColimit _).comp_coconePointUniqueUpToIso_hom c.isColimit₂ ⟨i⟩) x

private theorem diskIso_cell (i : c.ι) (x : 𝔻 n) : c.g₂ ((diskIso c).hom ⟨i, x⟩) = c.cell i x := by
  rw [diskIso_apply, AttachCells.cell_def]
  rfl

private theorem m_boundaryIso (i : c.ι) (x : ∂𝔻 n) :
    c.m ((boundaryIso c).hom ⟨i, x⟩) = (diskIso c).hom ⟨i, diskBoundaryInclusion n x⟩ := by
  rw [boundaryIso_apply, diskIso_apply]
  exact ConcreteCategory.congr_hom (c.hm i) x

private theorem boundary_cell (i : c.ι) (x : ∂𝔻 n) :
    c.cell i (diskBoundaryInclusion n x) = f (c.g₁ (c.cofan₁.inj i x)) := by
  have h := ConcreteCategory.congr_hom c.isPushout.w (c.cofan₁.inj i x)
  change f (c.g₁ (c.cofan₁.inj i x)) = c.g₂ (c.m (c.cofan₁.inj i x)) at h
  rw [← boundaryIso_apply, m_boundaryIso, diskIso_cell, boundaryIso_apply] at h
  exact h.symm

private theorem m_injective : Function.Injective c.m := by
  intro a b h
  obtain ⟨⟨i, x⟩, rfl⟩ := (TopCat.homeoOfIso (boundaryIso c)).surjective a
  obtain ⟨⟨j, y⟩, rfl⟩ := (TopCat.homeoOfIso (boundaryIso c)).surjective b
  change c.m ((boundaryIso c).hom ⟨i, x⟩) = c.m ((boundaryIso c).hom ⟨j, y⟩) at h
  rw [m_boundaryIso, m_boundaryIso] at h
  have he := (TopCat.homeoOfIso (diskIso c)).injective h
  have hij : i = j := congrArg Sigma.fst he
  subst j
  have hxy := (TopCat.mono_iff_injective (diskBoundaryInclusion n)).1 inferInstance
    (Sigma.mk.inj_iff.1 he).2.eq
  rw [hxy]

private theorem diskIso_mem_range_m (i : c.ι) (x : 𝔻 n) :
    (diskIso c).hom ⟨i, x⟩ ∈ range c.m ↔ ‖coord x‖ = 1 := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨⟨j, y⟩, rfl⟩ := (TopCat.homeoOfIso (boundaryIso c)).surjective b
    change c.m ((boundaryIso c).hom ⟨j, y⟩) = (diskIso c).hom ⟨i, x⟩ at hb
    rw [m_boundaryIso] at hb
    have h := (TopCat.homeoOfIso (diskIso c)).injective hb
    have hj : j = i := congrArg Sigma.fst h
    subst j
    have hx : diskBoundaryInclusion n y = x := (Sigma.mk.inj_iff.1 h).2.eq
    rw [← hx, boundary_norm]
  · intro hx
    exact ⟨(boundaryIso c).hom ⟨i, boundaryOf x hx⟩, by rw [m_boundaryIso, boundaryOf_inclusion]⟩

private theorem old_or_cell (z : Z) : (∃ a : X, f a = z) ∨ ∃ (i : c.ι) (x : 𝔻 n), c.cell i x = z := by
  have h := Types.eq_or_eq_of_isPushout (c.isPushout.map (forget TopCat)) z
  rcases h with ho | ⟨b, hb⟩
  · exact .inl ho
  · obtain ⟨⟨i, x⟩, rfl⟩ := (TopCat.homeoOfIso (diskIso c)).surjective b
    exact .inr ⟨i, x, (diskIso_cell c i x).symm.trans hb⟩

private theorem cell_eq_old_iff (i : c.ι) (x : 𝔻 n) (a : X) :
    c.cell i x = f a ↔ ∃ y : ∂𝔻 n, diskBoundaryInclusion n y = x ∧ c.g₁ (c.cofan₁.inj i y) = a := by
  constructor
  · intro ha
    let h := c.isPushout.flip.map (forget TopCat)
    obtain ⟨b, hb, hba⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit h.isColimit
      (m_injective c) ((diskIso c).hom ⟨i, x⟩) a).1 ((diskIso_cell c i x).trans ha)
    obtain ⟨⟨j, y⟩, rfl⟩ := (TopCat.homeoOfIso (boundaryIso c)).surjective b
    change c.m ((boundaryIso c).hom ⟨j, y⟩) = (diskIso c).hom ⟨i, x⟩ at hb
    rw [m_boundaryIso] at hb
    have he := (TopCat.homeoOfIso (diskIso c)).injective hb
    have hij : j = i := congrArg Sigma.fst he
    subst j
    refine ⟨y, (Sigma.mk.inj_iff.1 he).2.eq, ?_⟩
    change c.g₁ ((boundaryIso c).hom ⟨i, y⟩) = a at hba
    rwa [boundaryIso_apply] at hba
  · rintro ⟨y, rfl, rfl⟩
    exact boundary_cell c i y

/-- A point of a characteristic disk is in the old-stage image precisely on its boundary. -/
theorem cell_mem_range_old (i : c.ι) (x : 𝔻 n) : c.cell i x ∈ range f ↔ ‖x.down.val‖ = 1 := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨y, rfl, _⟩ := (cell_eq_old_iff c i x a).1 ha.symm
    exact boundary_norm y
  · intro hx
    exact ⟨c.g₁ (c.cofan₁.inj i (boundaryOf x hx)), by rw [← boundary_cell, boundaryOf_inclusion]⟩

private theorem eq_of_cellInterior_eq {i j : c.ι} {x y : 𝔻 n} (hx : ‖coord x‖ < 1)
    (hxy : c.cell i x = c.cell j y) : (⟨i, x⟩ : Σ _ : c.ι, (𝔻 n : TopCat.{u})) = ⟨j, y⟩ := by
  let m := (forget TopCat).map c.m
  let g := (forget TopCat).map c.g₁
  let sq := c.isPushout.flip.map (forget TopCat)
  let e := sq.isColimit.coconePointUniqueUpToIso (Types.Pushout.isColimitCocone m g)
  have he (k : c.ι) (z : 𝔻 n) :
      e.hom (c.cell k z) = Types.Pushout.inl m g ((diskIso c).hom ⟨k, z⟩) :=
    (congrArg e.hom (diskIso_cell c k z).symm).trans
      (ConcreteCategory.congr_hom
        (sq.isColimit.comp_coconePointUniqueUpToIso_hom (Types.Pushout.isColimitCocone m g) WalkingSpan.left)
        ((diskIso c).hom ⟨k, z⟩))
  have hm : Mono m := (CategoryTheory.mono_iff_injective _).2 (m_injective c)
  have hh := congrArg e.hom hxy
  rw [he, he] at hh
  have hr := (Types.Pushout.quot_mk_eq_iff m g
    (Sum.inl ((diskIso c).hom ⟨i, x⟩)) (Sum.inl ((diskIso c).hom ⟨j, y⟩))).1 hh
  rw [Types.Pushout.inl_rel'_inl_iff] at hr
  rcases hr with heq | ⟨a, _, _, ha, _⟩
  · exact (TopCat.homeoOfIso (diskIso c)).injective heq
  · exact (hx.ne ((diskIso_mem_range_m c i x).1 ⟨a, ha.symm⟩)).elim

private theorem isOpen_of_preimage_legs {U : Set Z} (hf : IsOpen (f ⁻¹' U))
    (hc : ∀ i, IsOpen (c.cell i ⁻¹' U)) : IsOpen U := by
  have hg : IsOpen (c.g₂ ⁻¹' U) :=
    (TopCat.isOpen_iff_of_isColimit c.cofan₂ c.isColimit₂ _).2 (fun ⟨i⟩ => hc i)
  apply (TopCat.isOpen_iff_of_isColimit _ c.isPushout.isColimit _).2
  rintro (_ | _ | _)
  · exact hf.preimage c.g₁.hom.continuous
  · exact hf
  · exact hg

private theorem isClosed_of_preimage_legs {U : Set Z} (hf : IsClosed (f ⁻¹' U))
    (hc : ∀ i, IsClosed (c.cell i ⁻¹' U)) : IsClosed U := by
  rw [← isOpen_compl_iff]
  exact isOpen_of_preimage_legs c hf.isOpen_compl (fun i => (hc i).isOpen_compl)

private def boundaryHomeo (n : ℕ) : (∂𝔻 n : TopCat.{u}) ≃ₜ {x : (𝔻 n : TopCat.{u}) | ‖coord x‖ = 1} where
  toFun x := ⟨diskBoundaryInclusion n x, boundary_norm x⟩
  invFun x := boundaryOf x.val x.property
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (diskBoundaryInclusion n).hom.continuous.subtype_mk _
  continuous_invFun := continuous_uliftUp.comp (((coord_continuous n).comp continuous_subtype_val).subtype_mk _)

private theorem boundary_isClosedEmbedding (n : ℕ) : IsClosedEmbedding (diskBoundaryInclusion.{u} n) :=
  (isClosed_eq (coord_continuous n).norm continuous_const).isClosedEmbedding_subtypeVal.comp
    (boundaryHomeo n).isClosedEmbedding

include c in
/-- The old insertion in the actual disk attachment is a closed embedding. -/
theorem oldIn_isClosedEmbedding : IsClosedEmbedding f := by
  have hf : Function.Injective f := Types.pushoutCocone_inr_injective_of_isColimit
    (c.isPushout.flip.map (forget TopCat)).isColimit (m_injective c)
  refine .of_continuous_injective_isClosedMap f.hom.continuous hf ?_
  intro S hS
  apply isClosed_of_preimage_legs c
  · rw [preimage_image_eq S hf]
    exact hS
  · intro i
    have he : c.cell i ⁻¹' (f '' S) =
        diskBoundaryInclusion n '' ((fun y => c.g₁ (c.cofan₁.inj i y)) ⁻¹' S) := by
      ext x
      constructor
      · rintro ⟨a, ha, hax⟩
        obtain ⟨y, hxy, rfl⟩ := (cell_eq_old_iff c i x a).1 hax.symm
        exact ⟨y, ha, hxy⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, (boundary_cell c i y).symm⟩
    rw [he]
    exact (boundary_isClosedEmbedding n).isClosedMap _
      (hS.preimage (c.g₁.hom.continuous.comp (c.cofan₁.inj i).hom.continuous))

private def innerDisk (n : ℕ) : Set (𝔻 n : TopCat.{u}) := {x | ‖coord x‖ < 1}

private theorem innerDisk_isOpen (n : ℕ) : IsOpen (innerDisk.{u} n) :=
  isOpen_lt (coord_continuous n).norm continuous_const

private def cellInterior (i : c.ι) : Set Z := c.cell i '' innerDisk n

private theorem independentCellImages {i j : c.ι} {S : Set (𝔻 n : TopCat.{u})}
    (hS : S ⊆ innerDisk n) {x : 𝔻 n} : c.cell j x ∈ c.cell i '' S ↔ j = i ∧ x ∈ S := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hs := eq_of_cellInterior_eq c (hS hy) he
    have hij : i = j := congrArg Sigma.fst hs
    subst j
    have hxy : y = x := (Sigma.mk.inj_iff.1 hs).2.eq
    exact ⟨rfl, hxy ▸ hy⟩
  · rintro ⟨rfl, hx⟩
    exact ⟨x, hx, rfl⟩

private theorem cellImage_isOpen (i : c.ι) {S : Set (𝔻 n : TopCat.{u})} (hS : IsOpen S)
    (hSi : S ⊆ innerDisk n) : IsOpen (c.cell i '' S) := by
  apply isOpen_of_preimage_legs c
  · have h : f ⁻¹' (c.cell i '' S) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      rintro a ⟨x, hx, hax⟩
      exact (hSi hx).ne ((cell_mem_range_old c i x).1 ⟨a, hax.symm⟩)
    rw [h]
    exact isOpen_empty
  · intro j
    by_cases hij : j = i
    · subst j
      have h : c.cell i ⁻¹' (c.cell i '' S) = S := by
        ext x
        exact (independentCellImages c hSi).trans (and_iff_right rfl)
      rwa [h]
    · have h : c.cell j ⁻¹' (c.cell i '' S) = ∅ := by
        exact Set.eq_empty_iff_forall_notMem.2 fun _ hx => hij ((independentCellImages c hSi).1 hx).1
      rw [h]
      exact isOpen_empty

private theorem cellInterior_isOpen (i : c.ι) : IsOpen (cellInterior c i) :=
  cellImage_isOpen c i (innerDisk_isOpen n) (Subset.rfl)

private theorem cellInterior_isSimplyConnected (i : c.ι) : IsSimplyConnected (cellInterior c i) := by
  let g : innerDisk.{u} n → Z := fun x => c.cell i x.val
  have hcont : Continuous g := (c.cell i).hom.continuous.comp continuous_subtype_val
  have hinj : Function.Injective g := by
    intro x y he
    exact Subtype.ext (Sigma.mk.inj_iff.1 (eq_of_cellInterior_eq c x.property he)).2.eq
  have hopen : IsOpenMap g := by
    intro S hS
    have hi : Subtype.val '' S ⊆ innerDisk n := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hImage : g '' S = c.cell i '' (Subtype.val '' S) := by
      rw [Set.image_image]
    rw [hImage]
    exact cellImage_isOpen c i ((innerDisk_isOpen n).isOpenMap_subtype_val _ hS) hi
  have he : range g = cellInterior c i := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  let e : innerDisk.{u} n ≃ₜ cellInterior c i :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr he)
  let B := Metric.ball (0 : Coordinates n) 1
  have hBall (x : innerDisk.{u} n) : coord x.val ∈ B := by
    change dist (coord x.val) 0 < 1
    rw [dist_zero_right]
    exact x.property
  let asDisk (x : B) : (𝔻 n : TopCat.{u}) :=
    ULift.up ⟨x.val, Metric.ball_subset_closedBall x.property⟩
  have hInner (x : B) : asDisk x ∈ innerDisk n := by
    have h : dist x.val 0 < 1 := x.property
    rwa [dist_zero_right] at h
  have hDisk : Continuous asDisk := continuous_uliftUp.comp
    (continuous_subtype_val.subtype_mk fun x : B => Metric.ball_subset_closedBall x.property)
  let b : innerDisk.{u} n ≃ₜ Metric.ball (0 : Coordinates n) 1 :=
    { toFun := fun x => ⟨coord x.val, hBall x⟩
      invFun := fun x => ⟨asDisk x, hInner x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((coord_continuous n).comp continuous_subtype_val).subtype_mk hBall
      continuous_invFun := hDisk.subtype_mk hInner }
  have : ContractibleSpace (Metric.ball (0 : Coordinates n) 1) := Metric.contractibleSpace_ball zero_lt_one
  exact (e.symm.trans b).toHomotopyEquiv.simplyConnectedSpace

private def collar (c : AttachCells.{u} (TopCat.RelativeCWComplex.basicCell n) f) : Set Z :=
  range f ∪ ⋃ i, c.cell i '' {x : 𝔻 n | (1 / 2 : ℝ) < ‖coord x‖}

private theorem cell_mem_collar (i : c.ι) (x : 𝔻 n) :
    c.cell i x ∈ collar c ↔ (1 / 2 : ℝ) < ‖coord x‖ := by
  refine ⟨?_, fun hx => .inr (mem_iUnion.2 ⟨i, x, hx, rfl⟩)⟩
  rintro (hx | hx)
  · rw [(cell_mem_range_old c i x).1 hx]
    norm_num
  · obtain ⟨j, y, hy, hxy⟩ := mem_iUnion.1 hx
    rcases (norm_le_one y).lt_or_eq with hy' | hy'
    · have he := eq_of_cellInterior_eq c hy' hxy
      have hij : j = i := congrArg Sigma.fst he
      subst j
      have : y = x := (Sigma.mk.inj_iff.1 he).2.eq
      exact this ▸ hy
    · have hx' : c.cell i x ∈ range f := hxy ▸ (cell_mem_range_old c j y).2 hy'
      rw [(cell_mem_range_old c i x).1 hx']
      norm_num

private theorem collar_isOpen : IsOpen (collar c) := by
  apply isOpen_of_preimage_legs c
  · have h : f ⁻¹' collar c = univ := eq_univ_iff_forall.2 fun a => .inl ⟨a, rfl⟩
    rw [h]
    exact isOpen_univ
  · intro i
    have h : c.cell i ⁻¹' collar c = {x | (1 / 2 : ℝ) < ‖coord x‖} := Set.ext (cell_mem_collar c i)
    rw [h]
    exact isOpen_lt continuous_const (coord_continuous n).norm

private theorem coords_rank (hn : 2 ≤ n) : 1 < Module.rank ℝ (Coordinates n) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < n by omega)

private theorem cellInterior_disjoint : Pairwise fun i j => cellInterior c i ∩ cellInterior c j ⊆ collar c := by
  intro i j hne z hz
  obtain ⟨x, hx, rfl⟩ := hz.1
  exact (hne ((independentCellImages c Subset.rfl).1 hz.2).1).elim

private def shell (n : ℕ) : Set (Coordinates n) := {x | (1 / 2 : ℝ) < ‖x‖ ∧ ‖x‖ < 1}

private theorem shell_isPathConnected (hn : 2 ≤ n) : IsPathConnected (shell n) := by
  let S := Metric.sphere (0 : Coordinates n) 1
  let R := Ioo (1 / 2 : ℝ) 1
  have hs : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (coords_rank hn) 0 zero_le_one)
  have hr : PathConnectedSpace R := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Ioo _ _).isPathConnected ⟨3 / 4, by norm_num [R]⟩)
  let F : S × R → Coordinates n := fun x => (x.2 : ℝ) • (x.1 : Coordinates n)
  have hF : Continuous F := (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)
  have he : range F = shell n := by
    ext x
    constructor
    · rintro ⟨⟨v, r⟩, rfl⟩
      have hv : ‖(v : Coordinates n)‖ = 1 := by
        have h : dist (v : Coordinates n) 0 = 1 := v.property
        rwa [dist_zero_right] at h
      have hrpos : 0 < (r : ℝ) := (by norm_num : (0 : ℝ) < 1 / 2).trans r.property.1
      change (1 / 2 : ℝ) < ‖(r : ℝ) • (v : Coordinates n)‖ ∧ ‖(r : ℝ) • (v : Coordinates n)‖ < 1
      rw [norm_smul, Real.norm_of_nonneg hrpos.le, hv, mul_one]
      exact r.property
    · intro hx
      have hp : 0 < ‖x‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hx.1
      let v : S := ⟨‖x‖⁻¹ • x, by
        change dist (‖x‖⁻¹ • x) 0 = 1
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']⟩
      refine ⟨(v, ⟨‖x‖, hx⟩), ?_⟩
      change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  rw [← he]
  exact isPathConnected_range hF

private theorem cellInterior_inter_collar (hn : 2 ≤ n) (i : c.ι) :
    IsPathConnected (cellInterior c i ∩ collar c) := by
  let g : shell n → Z := fun x => c.cell i
    (ULift.up ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property.2.le⟩)
  have hg : Continuous g := (c.cell i).hom.continuous.comp
    (continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _))
  have hr : range g = cellInterior c i ∩ collar c := by
    ext a
    constructor
    · rintro ⟨x, rfl⟩
      let y : (𝔻 n : TopCat.{u}) := ULift.up
        ⟨x.val, by simpa only [Metric.mem_closedBall, dist_zero_right] using x.property.2.le⟩
      exact ⟨⟨y, x.property.2, rfl⟩, (cell_mem_collar c i y).2 x.property.1⟩
    · rintro ⟨⟨x, hx, rfl⟩, hV⟩
      exact ⟨⟨coord x, (cell_mem_collar c i x).1 hV, hx⟩, rfl⟩
  have : PathConnectedSpace (shell n) := isPathConnected_iff_pathConnectedSpace.1 (shell_isPathConnected hn)
  rw [← hr]
  exact isPathConnected_range hg

private theorem collar_cover (z : Z) : collar c ∈ 𝓝 z ∨ ∃ i, cellInterior c i ∈ 𝓝 z := by
  obtain ⟨a, rfl⟩ | ⟨i, x, rfl⟩ := old_or_cell c z
  · exact .inl ((collar_isOpen c).mem_nhds (.inl ⟨a, rfl⟩))
  · rcases (norm_le_one x).lt_or_eq with hx | hx
    · exact .inr ⟨i, (cellInterior_isOpen c i).mem_nhds ⟨x, hx, rfl⟩⟩
    · exact .inl ((collar_isOpen c).mem_nhds (.inl ((cell_mem_range_old c i x).2 hx)))

private def radialEnd (n : ℕ) : C((𝔻 n : TopCat.{u}), (𝔻 n : TopCat.{u})) where
  toFun x := ULift.up ⟨(max (1 / 2 : ℝ) ‖coord x‖)⁻¹ • coord x, by
    have hp : 0 < max (1 / 2 : ℝ) ‖coord x‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
    change dist ((max (1 / 2 : ℝ) ‖coord x‖)⁻¹ • coord x) 0 ≤ 1
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_eq_div]
    exact (div_le_one hp).2 (le_max_right _ _)⟩
  continuous_toFun := continuous_uliftUp.comp (((continuous_const.max (coord_continuous n).norm).inv₀
    (fun x => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)))).smul
      (coord_continuous n) |>.subtype_mk _)

private def diskPush (n : ℕ) : C((𝔻 n : TopCat.{u}) × I, (𝔻 n : TopCat.{u})) where
  toFun z := ULift.up ⟨(1 - (z.2 : ℝ)) • coord z.1 + (z.2 : ℝ) • coord (radialEnd n z.1),
    convex_closedBall _ _ z.1.down.property (radialEnd n z.1).down.property
      (sub_nonneg.mpr z.2.property.2) z.2.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by
    refine continuous_uliftUp.comp ?_
    refine (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      ((coord_continuous n).comp continuous_fst)).add ((continuous_subtype_val.comp continuous_snd).smul
      ((coord_continuous n).comp ((radialEnd n).continuous.comp continuous_fst)))).subtype_mk _

private theorem diskPush_zero (x : 𝔻 n) : diskPush n (x, 0) = x := by
  apply ULift.ext
  apply Subtype.ext
  change (1 - ((0 : I) : ℝ)) • coord x + ((0 : I) : ℝ) • coord (radialEnd n x) = coord x
  simp

private theorem diskPush_one (x : 𝔻 n) : diskPush n (x, 1) = radialEnd n x := by
  apply ULift.ext
  apply Subtype.ext
  change (1 - ((1 : I) : ℝ)) • coord x + ((1 : I) : ℝ) • coord (radialEnd n x) = coord (radialEnd n x)
  simp

private theorem radialEnd_norm (x : 𝔻 n) (hx : (1 / 2 : ℝ) < ‖coord x‖) : ‖coord (radialEnd n x)‖ = 1 := by
  have hp : 0 < ‖coord x‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans hx
  change ‖(max (1 / 2 : ℝ) ‖coord x‖)⁻¹ • coord x‖ = 1
  rw [max_eq_right hx.le, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

private theorem diskPush_boundary (x : (∂𝔻 n : TopCat.{u})) (t : I) :
    diskPush n (diskBoundaryInclusion n x, t) = diskBoundaryInclusion n x := by
  let y : (𝔻 n : TopCat.{u}) := diskBoundaryInclusion n x
  have hy : coord (radialEnd n y) = coord y := by
    change (max (1 / 2 : ℝ) ‖coord y‖)⁻¹ • coord y = coord y
    rw [show ‖coord y‖ = 1 from boundary_norm x, max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1), inv_one, one_smul]
  apply ULift.ext
  apply Subtype.ext
  change (1 - (t : ℝ)) • coord y + (t : ℝ) • coord (radialEnd n y) = coord y
  rw [hy, ← add_smul, sub_add_cancel, one_smul]

private def oldFamily (f : X ⟶ Z) : X ⟶ TopCat.of C(I, Z) :=
  TopCat.ofHom
    { toFun := fun a => ContinuousMap.const I (f a)
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
        (f.hom.continuous.comp continuous_fst) }

private def diskFamily (i : c.ι) : (𝔻 n : TopCat.{u}) ⟶ TopCat.of C(I, Z) :=
  TopCat.ofHom (((c.cell i).hom.comp (diskPush n)).curry)

private def sheetsFamily : c.cofan₂.pt ⟶ TopCat.of C(I, Z) :=
  c.isColimit₂.desc (Cofan.mk _ (diskFamily c))

@[reassoc]
private theorem sheetFamily_inj (i : c.ι) : c.cofan₂.inj i ≫ sheetsFamily c = diskFamily c i :=
  c.isColimit₂.fac _ ⟨i⟩

private theorem attachmentFamily_square : c.g₁ ≫ oldFamily f = c.m ≫ sheetsFamily c := by
  apply Cofan.IsColimit.hom_ext c.isColimit₁
  intro i
  rw [← Category.assoc, c.hm_assoc, sheetFamily_inj]
  apply TopCat.ext
  intro x
  apply ContinuousMap.ext
  intro t
  change f (c.g₁ (c.cofan₁.inj i x)) = c.cell i (diskPush n (diskBoundaryInclusion n x, t))
  rw [diskPush_boundary, boundary_cell]

/-- Curry the disk deformation in the compact interval variable before gluing it across the
actual attaching square. This gives a continuous family on the attachment itself. -/
private def attachmentFamily : Z ⟶ TopCat.of C(I, Z) :=
  c.isPushout.desc (oldFamily f) (sheetsFamily c) (attachmentFamily_square c)

private def attachmentPush : C(Z × I, Z) := (attachmentFamily c).hom.uncurry

private theorem attachmentPush_old (a : X) (t : I) : attachmentPush c (f a, t) = f a := by
  have h := ConcreteCategory.congr_hom (c.isPushout.inl_desc _ _ (attachmentFamily_square c)) a
  exact congrArg (fun p : C(I, Z) => p t) h

private theorem attachmentPush_cell (i : c.ι) (x : 𝔻 n) (t : I) :
    attachmentPush c (c.cell i x, t) = c.cell i (diskPush n (x, t)) := by
  have h : c.cell i ≫ attachmentFamily c = diskFamily c i := by
    rw [AttachCells.cell_def_assoc]
    change c.cofan₂.inj i ≫ c.g₂ ≫ c.isPushout.desc _ _ (attachmentFamily_square c) = _
    rw [c.isPushout.inr_desc, sheetFamily_inj]
  exact congrArg (fun p : C(I, Z) => p t) (ConcreteCategory.congr_hom h x)

private theorem attachmentPush_zero (z : Z) : attachmentPush c (z, 0) = z := by
  obtain ⟨a, rfl⟩ | ⟨i, x, rfl⟩ := old_or_cell c z
  · exact attachmentPush_old c a 0
  · rw [attachmentPush_cell, diskPush_zero]

private theorem attachmentPush_one_mem_old (z : Z) (hz : z ∈ collar c) :
    attachmentPush c (z, 1) ∈ range f := by
  obtain ⟨a, rfl⟩ | ⟨i, x, rfl⟩ := old_or_cell c z
  · exact ⟨a, attachmentPush_old c a 1|>.symm⟩
  · rw [attachmentPush_cell, diskPush_one, cell_mem_range_old]
    exact radialEnd_norm x ((cell_mem_collar c i x).1 hz)

private theorem joined_of_mem_collar {z : Z} (hz : z ∈ collar c) : ∃ a : X, Joined (f a) z := by
  obtain ⟨a, ha⟩ := attachmentPush_one_mem_old c z hz
  let γ : Path z (f a) :=
    { toFun := fun t => attachmentPush c (z, t)
      continuous_toFun := (attachmentPush c).continuous.comp (continuous_const.prodMk continuous_id)
      source' := attachmentPush_zero c z
      target' := ha.symm }
  exact ⟨a, ⟨γ.symm⟩⟩

include c in
/-- Every point of an attachment of disks of dimension at least two is joined to the old space. -/
theorem exists_joined_oldIn (hn : 2 ≤ n) (z : Z) : ∃ a : X, Joined (f a) z := by
  obtain hz | ⟨i, hi⟩ := collar_cover c z
  · exact joined_of_mem_collar c (mem_of_mem_nhds hz)
  · obtain ⟨x, hx, hV⟩ := (cellInterior_inter_collar c hn i).nonempty
    obtain ⟨a, ha⟩ := joined_of_mem_collar c hV
    exact ⟨a, ha.trans ((cellInterior_isSimplyConnected c i).isPathConnected.joinedIn
      x hx z (mem_of_mem_nhds hi)).joined⟩

include c in
/-- A path between two points of the old space is homotopic, with its endpoints fixed,
to the image of a path in the old space. -/
theorem exists_path_homotopic_oldIn (hn : 2 ≤ n) {a b : X} (γ : Path (f a) (f b)) :
    ∃ δ : Path a b, (δ.map f.hom.continuous).Homotopic γ := by
  obtain ⟨γ', hγ', hγ⟩ := γ.homotopicInto_of_openCover (collar_cover c)
    (cellInterior_isSimplyConnected c) (cellInterior_inter_collar c hn) (cellInterior_disjoint c)
    (.inl ⟨a, rfl⟩) (.inl ⟨b, rfl⟩)
  let e := (oldIn_isClosedEmbedding c).isEmbedding.toHomeomorph
  let g : I → range f := fun t => ⟨attachmentPush c (γ' t, 1),
    attachmentPush_one_mem_old c _ (hγ' ⟨t, rfl⟩)⟩
  have g_apply (t : I) : f (e.symm (g t)) = attachmentPush c (γ' t, 1) :=
    congrArg Subtype.val (e.apply_symm_apply (g t))
  let δ : Path a b :=
    { toFun := e.symm ∘ g
      continuous_toFun := e.symm.continuous.comp (((attachmentPush c).continuous.comp
        (γ'.continuous.prodMk continuous_const)).subtype_mk _)
      source' := (oldIn_isClosedEmbedding c).injective (by
        rw [Function.comp_apply, g_apply, γ'.source, attachmentPush_old])
      target' := (oldIn_isClosedEmbedding c).injective (by
        rw [Function.comp_apply, g_apply, γ'.target, attachmentPush_old]) }
  have H : γ'.Homotopic (δ.map f.hom.continuous) := by
    refine ⟨{ toFun := fun z => attachmentPush c (γ' z.2, z.1)
              continuous_toFun := (attachmentPush c).continuous.comp
                ((γ'.continuous.comp continuous_snd).prodMk continuous_fst)
              map_zero_left := fun t => attachmentPush_zero c (γ' t)
              map_one_left := fun t => (g_apply t).symm
              prop' := ?_ }⟩
    intro t r hr
    rcases hr with rfl | rfl
    · change attachmentPush c (γ' 0, t) = γ' 0
      rw [γ'.source, attachmentPush_old]
    · change attachmentPush c (γ' 1, t) = γ' 1
      rw [γ'.target, attachmentPush_old]
  exact ⟨δ, H.symm.trans hγ.symm⟩

include c in
/-- Attaching disks of dimension at least two to a simply connected space preserves
simple connectivity of the actual attachment. -/
theorem simplyConnectedSpace (hn : 2 ≤ n) [SimplyConnectedSpace X] : SimplyConnectedSpace Z := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨?_, ?_⟩
  · obtain ⟨a⟩ := PathConnectedSpace.nonempty (X := X)
    refine ⟨⟨f a⟩, fun x y => ?_⟩
    obtain ⟨b, hb⟩ := exists_joined_oldIn c hn x
    obtain ⟨d, hd⟩ := exists_joined_oldIn c hn y
    exact hb.symm.trans (((PathConnectedSpace.joined b d).map f.hom.continuous).trans hd)
  · intro z γ
    obtain ⟨a, ⟨p⟩⟩ := exists_joined_oldIn c hn z
    obtain ⟨δ, hδ⟩ := exists_path_homotopic_oldIn c hn (p.trans (γ.trans p.symm))
    have h : (p.trans (γ.trans p.symm)).Homotopic (Path.refl (f a)) :=
      hδ.symm.trans ((SimplyConnectedSpace.paths_homotopic δ (Path.refl a)).map f.hom)
    let e : FundamentalGroupoid.mk (f a) ⟶ FundamentalGroupoid.mk z := Path.Homotopic.Quotient.mk p
    let q : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z := Path.Homotopic.Quotient.mk γ
    have he : e ≫ q ≫ CategoryTheory.inv e = 𝟙 _ := by
      rw [← Groupoid.inv_eq_inv]
      exact Quotient.sound h
    have hγ : q = 𝟙 (FundamentalGroupoid.mk z) := by
      simpa using congrArg (fun k => CategoryTheory.inv e ≫ k ≫ e) he
    exact Path.Homotopic.Quotient.exact hγ

end

end DiskAttachment
