module

import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.LeftFibrationStrictCap
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! Regression for strictifying a cap over the source vertex of the walking arrow. -/

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev Base : SSet.{0} := Δ[1]
private abbrev K : SSet.{0} := coherentIso
private abbrev A : Base.Subcomplex := stdSimplex.face {0}
private abbrev p : Base ⊗ K ⟶ Base := fst Base K
private abbrev R := A.preimage p

private noncomputable def intoR : K ⟶ R.toSSet :=
  Subcomplex.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) (by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    change ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Base).app _ x) ∈ A.obj _
    rw [stdSimplex.mem_face_iff]
    intro j
    change (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
    simp)

private instance : IsIso intoR := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨n⟩⟩
  rw [isIso_iff_bijective]
  constructor
  · intro x y e
    exact congrArg (fun z : R.toSSet _⦋n⦌ ↦ z.val.2) e
  · rintro ⟨⟨s, x⟩, hs⟩
    refine ⟨x, Subtype.ext (Prod.ext ?_ rfl)⟩
    change s ∈ A.obj _ at hs
    rw [stdSimplex.mem_face_iff] at hs
    apply stdSimplex.ext
    intro j
    exact (Finset.mem_singleton.mp (hs j)).symm

private noncomputable def e : (Δ[0] : SSet.{0}) ⟶ R.toSSet := coherentIso.sourceInclusion ≫ intoR
private noncomputable def E : R.toSSet.Subcomplex := Subcomplex.range e

private theorem hEanodyne : leftAnodyneExtensions E.ι := by
  have : Mono coherentIso.sourceInclusion.{0} := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono e := inferInstanceAs (Mono (_ ≫ intoR))
  have he : leftAnodyneExtensions e := leftFibrations.llp.comp_mem _ _ leftAnodyneExtensions_coherentSource
    (leftFibrations.llp.of_isIso intoR)
  let b := asIso (Subcomplex.toRange e)
  have hbe : leftAnodyneExtensions (b.hom ≫ E.ι) := by simpa [b, E] using he
  have h := leftFibrations.llp.comp_mem _ _ (leftFibrations.llp.of_isIso b.inv) hbe
  change leftAnodyneExtensions (b.inv ≫ b.hom ≫ E.ι) at h
  have hb : b.inv ≫ b.hom ≫ E.ι = E.ι := b.inv_hom_id_assoc E.ι
  exact hb ▸ h

private theorem hEleft : leftFibrations (E.ι ≫ A.fromPreimage p) := by
  have : Mono coherentIso.sourceInclusion.{0} := stdSimplex.isTerminalObj₀.mono_from _
  have : Mono e := inferInstanceAs (Mono (_ ≫ intoR))
  have : IsIso (E.ι ≫ A.fromPreimage p) := isIso_of_isTerminal
    (IsTerminal.ofIso stdSimplex.isTerminalObj₀ (asIso (Subcomplex.toRange e)))
    (IsTerminal.ofIso stdSimplex.isTerminalObj₀ (stdSimplex.faceSingletonIso (0 : Fin 2))) _
  exact rlp_of_isIso _ _

private theorem hpleft : leftFibrations p := by
  have hk : leftFibrations (terminal.from K) := by
    rintro _ _ _ @⟨n, i, hi⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  exact leftFibrations.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct Base K) terminalIsTerminal).flip hk

example : (stdSimplex.obj₀Equiv.symm 1, coherentIso.x₁) ∈
    (strictCapSubcomplex R E).obj (op ⦋0⦌) := by
  rintro ⟨⟨n⟩⟩ α h
  change Base.map α (stdSimplex.obj₀Equiv.symm 1) ∈ A.obj _ at h
  rw [stdSimplex.mem_face_iff] at h
  have h' := h 0
  change (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) at h'
  exact ((by decide : (1 : Fin 2) ≠ 0) (Finset.mem_singleton.mp h')).elim

example : (stdSimplex.obj₀Equiv.symm 0, coherentIso.x₁) ∉
    (strictCapSubcomplex R E).obj (op ⦋0⦌) := by
  intro h
  have hx : (stdSimplex.obj₀Equiv.symm 0, coherentIso.x₁) ∈ R.obj (op ⦋0⦌) := by
    change stdSimplex.obj₀Equiv.symm 0 ∈ A.obj (op ⦋0⦌)
    rw [stdSimplex.mem_face_iff]
    intro j
    have hj : j = 0 := Fin.eq_zero j
    rw [hj]
    change (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
    simp
  let x : R.toSSet _⦋0⦌ := ⟨_, hx⟩
  have hE : x ∈ E.obj (op ⦋0⦌) := by
    rw [← strictCapSubcomplex_preimage R E]
    exact h
  obtain ⟨y, hy⟩ := hE
  have hconst : coherentIso.sourceInclusion.app (op ⦋0⦌) y = coherentIso.x₀.{0} := by
    rw [coherentIso.sourceInclusion_eq_const]
    change coherentIso.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op coherentIso.x₀ = coherentIso.x₀
    have hh : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [hh, op_id]
    exact ConcreteCategory.congr_hom (coherentIso.map_id (op ⦋0⦌)) _
  have hvertex := congrArg (fun z : R.toSSet _⦋0⦌ ↦ z.val.2) hy
  change coherentIso.sourceInclusion.app (op ⦋0⦌) y = coherentIso.x₁.{0} at hvertex
  rw [hconst] at hvertex
  exact Bool.false_ne_true (congrArg (fun x : K _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) hvertex)

-- The strict cap is a left fibration and recovers the original overlap over `A`.
example :
    let F := strictCapSubcomplex R E
    ∃ j : E.toSSet ⟶ F.toSSet,
      leftFibrations (F.ι ≫ p) ∧ j ≫ F.ι = E.ι ≫ R.ι ∧
      IsPullback j (E.ι ≫ A.fromPreimage p) (F.ι ≫ p) A.ι :=
  exists_leftFibration_strictCap A hpleft E hEleft hEanodyne
