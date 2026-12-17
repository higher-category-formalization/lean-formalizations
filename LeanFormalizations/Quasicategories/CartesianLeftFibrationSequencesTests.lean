module

import LeanFormalizations.Quasicategories.CartesianLeftFibrationSequences
import LeanFormalizations.Quasicategories.Isofibrations

/-! A tower of split inclusions of standard simplices, with the walking isomorphism at stage zero. -/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev simplexSequence : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence (X := fun n ↦ (Δ[n] : SSet.{0}))
    (fun n ↦ stdSimplex.map (SimplexCategory.δ (Fin.last n).succ))

private theorem simplexExtension (n : ℕ) {Y : SSet.{0}} (q : Y ⟶ simplexSequence.obj n)
    (hq : leftFibrations q) :
    ∃ (Y' : SSet.{0}) (q' : Y' ⟶ simplexSequence.obj (n + 1)) (e : Y ⟶ Y'),
      leftFibrations q' ∧ IsPullback e q q' (simplexSequence.map (homOfLE (n.le_add_right 1))) := by
  let s := simplexSequence.map (homOfLE (n.le_add_right 1))
  let r : simplexSequence.obj (n + 1) ⟶ simplexSequence.obj n :=
    stdSimplex.map (SimplexCategory.σ (Fin.last n))
  have hsr : s ≫ r = 𝟙 _ := by
    dsimp only [s, r]
    rw [Functor.ofSequence_map_homOfLE_succ]
    change stdSimplex.map (SimplexCategory.δ (Fin.last n).succ) ≫
      stdSimplex.map (SimplexCategory.σ (Fin.last n)) = 𝟙 (Δ[n] : SSet.{0})
    rw [← stdSimplex.map_comp, SimplexCategory.δ_comp_σ_succ]
    exact stdSimplex.map_id _
  have hpb := IsPullback.of_hasPullback q r
  have hid : IsPullback (𝟙 Y) q q (s ≫ r) := by rw [hsr]; exact IsPullback.of_id_fst
  exact ⟨_, _, _, leftFibrations.of_isPullback hpb hq, hid.of_right' hpb⟩

private abbrev initialStep : (0 : ℕ) ⟶ 3 := homOfLE (by decide)

private noncomputable abbrev initialProjection : (Δ[0] : SSet.{0}) ⨯ coherentIso.{0} ⟶ Δ[0] :=
  prod.fst

example : ∃ x y : coherentIso.{0} _⦋0⦌, x ≠ y ∧ Nonempty (Edge x y) := by
  refine ⟨_, _, ?_, ⟨coherentIso.hom⟩⟩
  intro h
  exact (by decide : false ≠ true) (congrArg (fun z ↦ (z.obj 0).as.down) h)

-- The recovery along a three-step composite has both original projections.
example :
    ∃ (E : ℕ ⥤ SSet.{0}) (π : E ⟶ simplexSequence)
      (e : (Δ[0] : SSet.{0}) ⨯ coherentIso.{0} ≅ E.obj 0),
      e.hom ≫ π.app 0 = initialProjection ∧ leftFibrations (π.app 3) ∧
      ∃ h : (Δ[0] : SSet.{0}) ⨯ coherentIso.{0} ≅
          pullback (π.app 3) (simplexSequence.map initialStep),
        h.hom ≫ pullback.fst _ _ = e.hom ≫ E.map initialStep ∧
        h.hom ≫ pullback.snd _ _ = initialProjection := by
  have hf : leftFibrations (terminal.from coherentIso.{0}) := by
    rintro _ _ _ @⟨n, k, hk⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  have h₀ : leftFibrations initialProjection :=
    leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ coherentIso.{0}).flip hf
  obtain ⟨E, π, e, he, hπ, hcart⟩ :=
    exists_cartesian_leftFibrationSequence simplexSequence simplexExtension initialProjection h₀
  let h := hcart initialStep
  refine ⟨E, π, e, he, hπ 3, e ≪≫ h.isoPullback, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, h.isoPullback_hom_fst]
  · rw [Iso.trans_hom, Category.assoc, h.isoPullback_hom_snd, he]

end LeanFormalizations.Quasicategories
