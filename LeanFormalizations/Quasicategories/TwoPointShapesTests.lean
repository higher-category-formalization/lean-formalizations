module

import LeanFormalizations.Quasicategories.TwoPointShapesWedge
import LeanFormalizations.Quasicategories.TwoPointShapesIntervals

/-! The two labels on one realized bead survive forgetting and postcomposition.
Maps from two end-to-end copies of the walking arrow need not put their joint
at either fixed end, and a pair failing the joint equation cannot descend. -/
open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories TwoPoint
open scoped Simplicial
namespace LeanFormalizations.Quasicategories.TwoPointTests
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev V := (Δ[0] : SSet.{0})
private abbrev E := (Δ[1] : SSet.{0})
private abbrev lo : V ⟶ E := stdSimplex.δ 1
private abbrev hi : V ⟶ E := stdSimplex.δ 0
private abbrev bead := mark lo hi
private abbrev pt := mark (𝟙 V) (𝟙 V)
private theorem ends_ne : lo ≠ hi := by
  intro e
  have bad : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.δ 0 := stdSimplex.{0}.map_injective e
  exact (by decide : SimplexCategory.δ (1 : Fin 2) ≠ SimplexCategory.δ 0) bad
private abbrev squash : E ⟶ V := stdSimplex.isTerminalObj₀.from E
private def erase : bead ⟶ pt := (homEquiv _ _).symm ⟨squash,
  stdSimplex.isTerminalObj₀.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

-- Requiring a monomorphism as the boundary marking would lose the coincident-endpoint case.
example : ¬ Mono pt.hom := by
  intro h
  have eq := (cancel_mono pt.hom).1 (stdSimplex.isTerminalObj₀.hom_ext (boundary.ι (1 : Fin 2) ≫ pt.hom) (boundary.ι 0 ≫ pt.hom))
  exact ends_ne (by simpa only [boundary.ι_ι] using (eq =≫ (boundary 1).ι))

private abbrev R (_ : Bool) := bead
private abbrev x (i : Bool) := labelled R i (𝟙 bead)
private abbrev across : x false ⟶ x true := CostructuredArrow.homMk (InducedCategory.homMk (𝟙 bead)) (by simp [x, labelled])

-- There is a morphism between these different labelled objects, and target change
-- keeps it; this is not a disjoint union of discrete indices or a set of images.
example : x false ≠ x true ∧ (inclusion R bead).obj (x false) = (inclusion R bead).obj (x true) ∧
    ((post R erase).map across).left.hom = 𝟙 bead ∧
    ((post R erase).obj (x true)).hom = erase := by
  refine ⟨fun h ↦ Bool.false_ne_true (congrArg (fun a : ShapedOver R bead ↦ (show Bool from a.left)) h), rfl, rfl, ?_⟩
  exact Category.id_comp _
example : IsTerminal (x true) := terminalLabel R true (𝟙 bead)

private theorem through (z : V ⟶ E) : z ≫ squash = 𝟙 V := stdSimplex.isTerminalObj₀.hom_ext _ _
private def bendLeft : Pieces bead bead bead where
  middle := lo
  left := squash ≫ lo
  right := 𝟙 E
  start := by rw [src_mark, ← Category.assoc, through, Category.id_comp]
  meetLeft := by rw [tgt_mark, ← Category.assoc, through, Category.id_comp]
  meetRight := by rw [src_mark]; exact Category.comp_id lo
  stop := Category.comp_id _
private def bendRight : Pieces bead bead bead where
  middle := hi
  left := 𝟙 E
  right := squash ≫ hi
  start := Category.comp_id _
  meetLeft := by rw [tgt_mark]; exact Category.comp_id hi
  meetRight := by rw [src_mark, ← Category.assoc, through, Category.id_comp]
  stop := by rw [tgt_mark, ← Category.assoc, through, Category.id_comp]
private abbrev glue := (wedgeEquiv bead bead bead).symm

example : glue bendLeft ≠ glue bendRight := fun h ↦ ends_ne (congrArg Pieces.middle ((wedgeEquiv ..).symm.injective h))
example : ¬ ∃ f : wedge bead bead ⟶ bead, first bead bead ≫ f.right = 𝟙 E ∧ second bead bead ≫ f.right = 𝟙 E := by
  rintro ⟨f,h₁,h₂⟩
  have h := joint_eq bead bead =≫ f.right
  rw [Category.assoc, Category.assoc, h₁, h₂, src_mark, tgt_mark] at h
  change hi ≫ 𝟙 E = lo ≫ 𝟙 E at h
  rw [Category.comp_id, Category.comp_id] at h
  exact ends_ne h.symm

end
end LeanFormalizations.Quasicategories.TwoPointTests
