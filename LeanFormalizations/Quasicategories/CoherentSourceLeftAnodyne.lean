module

public import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
public import LeanFormalizations.Quasicategories.Isofibrations

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

/-!
# Left-anodyne inclusion of the coherent source

An ordinary anodyne map with Kan codomain lifts against every left fibration.
Indeed, any lifting square pulls back to a left fibration over that Kan
complex, where the existing Kan fibration theorem applies. The source of
the coherent isomorphism is the composite of the first one-horn inclusion
and the ordinary-anodyne forward edge. Its target is Kan.

This gives the left lifting test for the interval used in Riehl–Verity
Definition 1.1.17, Lemma D.1.13, and Proposition D.5.2. The base-change
step uses HTT Lemma 2.1.3.3.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet LeanFormalizations.CompleteSegalSpaces

/-- An ordinary anodyne map into a Kan complex is left anodyne. -/
theorem leftAnodyneExtensions_of_anodyneExtensions_of_kanComplex {A B : SSet.{u}}
    [B.KanComplex] {i : A ⟶ B} (hi : anodyneExtensions i) : leftAnodyneExtensions i := by
  intro X Y p hp
  refine ⟨fun {a b} sq ↦ ?_⟩
  let q := pullback.snd p b
  have hq : leftFibrations q := MorphismProperty.pullback_snd (P := leftFibrations) _ _ hp
  have hKan := fibration_of_leftFibrations_of_kanComplex q hq
  have pullbackSq : CommSq (pullback.lift a i sq.w) i q (𝟙 B) := ⟨by simp [q]⟩
  obtain ⟨l⟩ := ((hi q ((SSet.modelCategoryQuillen.fibration_iff _).1 hKan)).sq_hasLift
    pullbackSq).exists_lift
  refine ⟨⟨⟨l.l ≫ pullback.fst p b, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, l.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc]
    change (l.l ≫ q) ≫ b = b
    rw [l.fac_right, Category.id_comp]

/-- The source of the walking coherent isomorphism lifts against every left fibration. -/
theorem leftAnodyneExtensions_coherentSource : leftAnodyneExtensions coherentIso.sourceInclusion.{u} := by
  let : coherentIso.{u}.KanComplex := (SSet.modelCategoryQuillen.fibration_iff _).2
    (fun _ _ j hj ↦ coherentIso.rlp_terminal_from j (SSet.modelCategoryQuillen.J_le_monomorphisms _ hj))
  apply leftAnodyneExtensions_of_anodyneExtensions_of_kanComplex
  let edge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have hSource : stdSimplex.δ (1 : Fin 2) ≫ edge = coherentIso.sourceInclusion := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
      SSet.yonedaEquiv_symm_zero, coherentIso.sourceInclusion_eq_const]
  rw [← hSource]
  exact anodyneExtensions.comp_mem _ _ anodyneExtensions_initialVertexStdSimplexOne
    anodyneExtensions_coherentIso_forwardEdge

-- Lift the identity of the walking isomorphism along a projection to it.
example :
    let q : coherentIso.{u} ⨯ coherentIso.{u} ⟶ coherentIso.{u} := prod.fst
    let a := coherentIso.sourceInclusion.{u} ≫ prod.lift (𝟙 coherentIso.{u}) (𝟙 coherentIso.{u})
    ∃ l : coherentIso.{u} ⟶ coherentIso.{u} ⨯ coherentIso.{u},
      coherentIso.sourceInclusion.{u} ≫ l = a ∧ l ≫ q = 𝟙 coherentIso.{u} := by
  let q : coherentIso.{u} ⨯ coherentIso.{u} ⟶ coherentIso.{u} := prod.fst
  let d : coherentIso.{u} ⟶ coherentIso.{u} ⨯ coherentIso.{u} := prod.lift (𝟙 _) (𝟙 _)
  let a := coherentIso.sourceInclusion.{u} ≫ d
  change ∃ l : coherentIso.{u} ⟶ coherentIso.{u} ⨯ coherentIso.{u},
    coherentIso.sourceInclusion.{u} ≫ l = a ∧ l ≫ q = 𝟙 coherentIso.{u}
  have hTerminal : leftFibrations (terminal.from coherentIso.{u}) := by
    rintro _ _ _ @⟨n, i, hi⟩
    exact coherentIso.rlp_terminal_from _ inferInstance
  have hq : leftFibrations q := leftFibrations.of_isPullback
    (IsPullback.of_hasBinaryProduct' coherentIso.{u} coherentIso.{u}).flip hTerminal
  let sq : CommSq a coherentIso.sourceInclusion.{u} q (𝟙 coherentIso.{u}) := ⟨by simp [a, d, q]⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_coherentSource q hq).sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

end LeanFormalizations.Quasicategories
