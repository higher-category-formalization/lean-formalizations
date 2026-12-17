module

import LeanFormalizations.Quasicategories.LeftFibrationCoproductExtensions
import LeanFormalizations.Quasicategories.Isofibrations

/-! A countable coproduct of split simplex inclusions with a walking-isomorphism fiber. -/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev A (i : ℕ) : SSet.{0} := Δ[i]
private abbrev B (i : ℕ) : SSet.{0} := Δ[i + 1]
private abbrev face (i : ℕ) : A i ⟶ B i := stdSimplex.map (SimplexCategory.δ (Fin.last i).succ)

private theorem faceExtension (i : ℕ) {V : SSet.{0}} (r : V ⟶ A i) (hr : leftFibrations r) :
    ∃ (W : SSet.{0}) (s : W ⟶ B i) (t : V ⟶ W), leftFibrations s ∧ IsPullback t r s (face i) := by
  let d : B i ⟶ A i := stdSimplex.map (SimplexCategory.σ (Fin.last i))
  have hd : face i ≫ d = 𝟙 _ := by
    change stdSimplex.map (SimplexCategory.δ (Fin.last i).succ) ≫
      stdSimplex.map (SimplexCategory.σ (Fin.last i)) = 𝟙 (Δ[i] : SSet.{0})
    rw [← stdSimplex.map_comp, SimplexCategory.δ_comp_σ_succ]
    exact stdSimplex.map_id _
  have hs := IsPullback.of_hasPullback r d
  have hid : IsPullback (𝟙 V) r r (face i ≫ d) := by rw [hd]; exact IsPullback.of_id_fst
  exact ⟨_, _, _, leftFibrations.of_isPullback hs hr, hid.of_right' hs⟩

example : ∃ x y : coherentIso.{0} _⦋0⦌, x ≠ y ∧ Nonempty (Edge x y) := by
  refine ⟨_, _, ?_, ⟨coherentIso.hom⟩⟩
  intro h
  exact (by decide : false ≠ true) (congrArg (fun z ↦ (z.obj 0).as.down) h)

private noncomputable abbrev projection : (∐ A) ⨯ coherentIso.{0} ⟶ ∐ A := prod.fst

example :
    ∃ (Y : SSet.{0}) (q : Y ⟶ ∐ B) (e : (∐ A) ⨯ coherentIso.{0} ⟶ Y),
      leftFibrations q ∧
      ∃ iso : (∐ A) ⨯ coherentIso.{0} ≅ pullback q (Limits.Sigma.map face),
        iso.hom ≫ pullback.fst _ _ = e ∧ iso.hom ≫ pullback.snd _ _ = projection := by
  have ht : leftFibrations (terminal.from coherentIso.{0}) := by
    rintro _ _ _ @⟨n, k, hk⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  have hp : leftFibrations projection :=
    leftFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' (∐ A) coherentIso.{0}).flip ht
  obtain ⟨Y, q, e, hq, h⟩ := exists_leftFibration_extension_sigmaMap face faceExtension projection hp
  exact ⟨Y, q, e, hq, h.isoPullback, h.isoPullback_hom_fst, h.isoPullback_hom_snd⟩

example (A₀ B₀ : Empty → SSet.{0}) (f : ∀ i, A₀ i ⟶ B₀ i)
    {X : SSet.{0}} (p : X ⟶ ∐ A₀) (hp : leftFibrations p) :
    ∃ (Y : SSet.{0}) (q : Y ⟶ ∐ B₀) (e : X ⟶ Y),
      leftFibrations q ∧ IsPullback e p q (Limits.Sigma.map f) :=
  exists_leftFibration_extension_sigmaMap f (fun i ↦ i.elim) p hp

end LeanFormalizations.Quasicategories
