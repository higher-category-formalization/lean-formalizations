module

import LeanFormalizations.Quasicategories.RightFibrationComponentLocalization
import LeanFormalizations.Quasicategories.RightFibrationTransportClass
import LeanFormalizations.Quasicategories.RightFibrationLocalizedTransport

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
open SSet KanHomotopyCategory

private abbrev B := (Δ[1] : SSet.{0})
private abbrev P := (Δ[0] : SSet.{0})

private abbrev initialPoint : P ⟶ B :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

-- The dual of the walking-arrow terminal endpoint example in LeftRightFibrations.
private theorem rightFibrations_initialPoint : rightFibrations initialPoint := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{0}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)), by
      apply (mem_horn_iff_notMem_range _ i).2
      refine ⟨0, (ne_of_gt hi).symm, ?_⟩
      rintro ⟨a, ha⟩
      have h := congrArg Fin.val ha
      change n + 1 = (0 : ℕ) at h
      omega⟩
  have hg : (g.app (op ⦋0⦌) v.val) 0 = 0 := by
    have hv := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    exact (congrArg (fun x : B _⦋0⦌ ↦ x 0) hv).symm
  have htop : SSet.yonedaEquiv g (Fin.last (n + 1)) = 0 := by
    have hv := SSet.yonedaEquiv_symm_app_objEquiv_symm (SSet.yonedaEquiv g)
      (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1)))
    rw [Equiv.symm_apply_apply] at hv
    exact (congrArg (fun x : B _⦋0⦌ ↦ x 0) hv).symm.trans hg
  refine CommSq.HasLift.mk' ⟨SSet.const (stdSimplex.obj₀Equiv.symm 0), ?_, ?_⟩
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · change _ ≫ SSet.const _ = g
    rw [SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    change (0 : Fin 2) = SSet.yonedaEquiv g j
    rw [← htop]
    apply le_antisymm _ (stdSimplex.monotone_apply _ (Fin.le_last j))
    change SSet.yonedaEquiv g (Fin.last (n + 1)) ≤ SSet.yonedaEquiv g j
    rw [htop]
    exact Fin.zero_le _

private theorem cofaces_unequal :
    initialPoint ≠ (stdSimplex.δ.{0} (0 : Fin 2) : P ⟶ B) := by
  intro e
  have e' : (stdSimplex.δ.{0} (1 : Fin 2) : P ⟶ B) = stdSimplex.δ (0 : Fin 2) :=
    (show (stdSimplex.δ.{0} (1 : Fin 2) : P ⟶ B) = initialPoint by
      rw [stdSimplex.δ_one_eq_const]).trans e
  have h := congrArg (fun f : P ⟶ B =>
    stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) e'
  exact (by decide : (0 : Fin 2) ≠ 1) h

private noncomputable def pointAtInitial :
    P ⟶ pullback initialPoint (stdSimplex.δ (1 : Fin 2) ≫ 𝟙 B) :=
  pullback.lift (𝟙 P) (𝟙 P) (by simp [stdSimplex.δ_one_eq_const]; rfl)

private theorem noPointAtTerminal
    (v : P ⟶ pullback initialPoint (stdSimplex.δ (0 : Fin 2) ≫ 𝟙 B)) : False := by
  apply cofaces_unequal
  have h := congrArg (v ≫ ·) (pullback.condition (f := initialPoint)
    (g := stdSimplex.δ (0 : Fin 2) ≫ 𝟙 B))
  rw [← Category.assoc, ← Category.assoc,
    show v ≫ pullback.fst _ _ = 𝟙 P from stdSimplex.isTerminalObj₀.hom_ext _ _,
    show v ≫ pullback.snd _ _ = 𝟙 P from stdSimplex.isTerminalObj₀.hom_ext _ _,
    Category.id_comp, Category.id_comp, Category.comp_id] at h
  exact h

-- Both total spaces are simplices. The missing terminal fiber still prevents
-- the inclusion from becoming invertible in the ordinary RFib localization.
private abbrev sourceRF : RightFibrationCategory B :=
  ⟨Over.mk initialPoint, rightFibrations_initialPoint⟩
private abbrev targetRF : RightFibrationCategory B := ⟨Over.mk (𝟙 B), rightFibrations.id_mem _⟩
private abbrev inclusionRF : sourceRF ⟶ targetRF :=
  ⟨Over.homMk initialPoint (Category.comp_id _)⟩

example : ¬ IsIso ((SimplicialComponents.projection _).map inclusionRF) := by
  intro h
  have hw := (RightFibrationCategory.pointwiseEquivalences_iff_isIso_projection_map
    inclusionRF).2 h
  let v := stdSimplex.δ.{0} (0 : Fin 2) ≫ 𝟙 B
  obtain ⟨r, _⟩ := hw v
  let b : P ⟶ pullback (𝟙 B) v := pullback.lift v (𝟙 P) (by simp)
  exact noPointAtTerminal (b ≫ r)

-- Unlike terminal evaluation, reverse transport in a right fibration need not be invertible.
private theorem reverseTransport_not_iso :
    ¬ IsIso (reverseEdgeTransport initialPoint rightFibrations_initialPoint (𝟙 B)) := by
  intro hh
  let := hh
  obtain ⟨f, _⟩ := Quot.mk_surjective
    (inv (reverseEdgeTransport initialPoint rightFibrations_initialPoint (𝟙 B)))
  exact noPointAtTerminal (pointAtInitial ≫ f)

-- The original coface at vertex zero is inverted; the other one still need not be.
example : IsIso (localizedEdgeVertexInclusion initialPoint rightFibrations_initialPoint (𝟙 B) 1) :=
  isIso_localizedEdgeVertexInclusion_initial _ _ _

private theorem localizedTerminalInclusion_not_iso :
    ¬ IsIso (localizedEdgeVertexInclusion initialPoint rightFibrations_initialPoint (𝟙 B) 0) :=
  fun h ↦ reverseTransport_not_iso
    ((isIso_localizedEdgeVertexInclusion_terminal_iff _ _ _).mp h)

#print axioms leftAnodyneExtensions_edgeVertexFiberInclusion_initial
#print axioms localizedEdgeVertexInclusion
#print axioms localizedEdgeVertexInclusion_eq_map
#print axioms reverseEdgeTransport_localized_triangle
#print axioms isIso_localizedEdgeVertexInclusion_initial
#print axioms reverseEdgeTransport_eq_localized_terminal_comp_inv_initial
#print axioms isIso_localizedEdgeVertexInclusion_terminal_iff
#print axioms localizedTerminalInclusion_not_iso

#print axioms rightVertexFiber
#print axioms rightEdgeSectionObj
#print axioms rightEdgeEvaluationClass
#print axioms isIso_rightEdgeEvaluationClass_terminal
#print axioms reverseEdgeTransport
#print axioms reverseEdgeTransport_eq_of_terminalSection
#print axioms reverseEdgeTransport_natural
#print axioms reverseTransport_not_iso

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
