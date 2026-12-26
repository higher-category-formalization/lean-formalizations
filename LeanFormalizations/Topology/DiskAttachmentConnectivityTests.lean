module

import LeanFormalizations.Topology.DiskAttachmentConnectivity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.NormNum

/-!
# A moving path in a two-cell attachment

Glue two disks by their boundary. A path in the second disk goes through its center, outside
the old image. It can be moved into the first disk without moving either endpoint.
-/

open CategoryTheory Limits HomotopicalAlgebra Set TopCat Topology
open scoped TopCat

namespace DiskAttachmentConnectivityTests

noncomputable section

private abbrev boundary := diskBoundaryInclusion.{0} 2
private abbrev total := pushout boundary boundary
private abbrev old : (𝔻 2 : TopCat.{0}) ⟶ total := pushout.inl _ _
private abbrev new : (𝔻 2 : TopCat.{0}) ⟶ total := pushout.inr _ _

private def oneCofanIsColimit (T : TopCat.{0}) :
    IsColimit (Cofan.mk T (fun _ : Unit => 𝟙 T)) :=
  Cofan.IsColimit.mk _ (fun s => s.inj ()) (fun s i => by cases i; simp) (fun s m h => by
    simpa using h ())

private def cell : AttachCells.{0} (TopCat.RelativeCWComplex.basicCell 2) old where
  ι := Unit
  π := fun _ => ()
  cofan₁ := Cofan.mk _ (fun _ => 𝟙 _)
  cofan₂ := Cofan.mk _ (fun _ => 𝟙 _)
  isColimit₁ := oneCofanIsColimit _
  isColimit₂ := oneCofanIsColimit _
  m := boundary
  hm _ := by simp
  g₁ := boundary
  g₂ := new
  isPushout := IsPushout.of_hasPushout _ _

private def center : (𝔻 2 : TopCat.{0}) :=
  ULift.up ⟨0, by simp⟩

private theorem center_outside_old : new center ∉ range old := by
  have h := DiskAttachment.cell_mem_range_old cell () center
  change new center ∈ range old ↔ ‖(center.down.val : EuclideanSpace ℝ (Fin 2))‖ = 1 at h
  simpa [center] using h

private theorem disk_simplyConnected : SimplyConnectedSpace (𝔻 2 : TopCat.{0}) := by
  have : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Metric.contractibleSpace_closedBall zero_le_one
  let e : (𝔻 2 : TopCat.{0}) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := Homeomorph.ulift
  exact e.toHomotopyEquiv.simplyConnectedSpace

/-- The original path visits the new cell's center and has distinct old-stage endpoints.
The attachment theorem compresses it into the original disk relative to both endpoints. -/
private theorem compressMovingPath (s t : (∂𝔻 2 : TopCat.{0})) (hst : s ≠ t) :
    let a := boundary s
    let b := boundary t
    old a ≠ old b ∧ ∃ γ : Path (old a) (old b), new center ∈ range γ ∧
      new center ∉ range old ∧ ∃ δ : Path a b, (δ.map old.hom.continuous).Homotopic γ := by
  intro a b
  have hold : Function.Injective old := (DiskAttachment.oldIn_isClosedEmbedding cell).injective
  have hinj : Function.Injective boundary := (TopCat.mono_iff_injective boundary).1 inferInstance
  have := disk_simplyConnected
  obtain ⟨pa⟩ := PathConnectedSpace.joined a center
  obtain ⟨pb⟩ := PathConnectedSpace.joined center b
  let q : Path (new a) (new b) := (pa.trans pb).map new.hom.continuous
  have h₀ : old a = new a := ConcreteCategory.congr_hom pushout.condition s
  have h₁ : old b = new b := ConcreteCategory.congr_hom pushout.condition t
  let γ := q.cast h₀ h₁
  refine ⟨fun h => hst (hinj (hold h)), γ, ?_, center_outside_old, ?_⟩
  · refine ⟨⟨1 / 2, by norm_num⟩, ?_⟩
    change new ((pa.trans pb) ⟨1 / 2, by norm_num⟩) = new center
    congr 1
    rw [Path.trans_apply]
    norm_num
  · exact DiskAttachment.exists_path_homotopic_oldIn cell (by decide) γ

example : ∃ (a b : (𝔻 2 : TopCat.{0})), old a ≠ old b ∧
    ∃ γ : Path (old a) (old b), new center ∈ range γ ∧ new center ∉ range old ∧
      ∃ δ : Path a b, (δ.map old.hom.continuous).Homotopic γ := by
  let s : (∂𝔻 2 : TopCat.{0}) := ULift.up ⟨PiLp.single 2 (0 : Fin 2) (1 : ℝ), by
    norm_num [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]⟩
  let t : (∂𝔻 2 : TopCat.{0}) := ULift.up ⟨PiLp.single 2 (0 : Fin 2) (-1 : ℝ), by
    norm_num [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]⟩
  have hst : s ≠ t := by
    intro h
    have hCoord := congrArg (fun x : (∂𝔻 2 : TopCat.{0}) => x.down.val (0 : Fin 2)) h
    norm_num [s, t, PiLp.single_apply] at hCoord
  exact ⟨boundary s, boundary t, compressMovingPath s t hst⟩

example : SimplyConnectedSpace total := by
  have := disk_simplyConnected
  exact DiskAttachment.simplyConnectedSpace cell (by decide)

end

end DiskAttachmentConnectivityTests
