module

import LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.FinalObjects
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Source-evaluation controls for a walking-arrow product

The projection has a forward noninvertible map between cocartesian sections.
Allowing all sections makes source evaluation fail the edge-boundary lift.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.CocartesianSectionEvaluationTests

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev P : SSet.{0} := Δ[0]

private instance : Quasicategory I := by
  let e := stdSimplex.isoNerve.{0} 1
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  exact quasicategory_of_innerFibration e.hom

private abbrev p : I ⨯ I ⟶ I := Limits.prod.fst

private theorem productPullback :
    IsPullback (Limits.prod.snd : I ⨯ I ⟶ I) p (terminal.from I) (terminal.from I) :=
  (IsPullback.of_hasBinaryProduct' I I).flip

private theorem projectionCocartesian : cocartesianFibrations p :=
  cocartesianFibrations_of_isPullback productPullback
    (cocartesianFibrations_of_isTerminal _ terminalIsTerminal)

private abbrev sourceEval := edgeSectionEvaluation p (𝟙 I) (1 : Fin 2)

private def productFamily {K : SSet.{0}} (t : I ⊗ K ⟶ I) : K ⟶ sectionSpace p (𝟙 I) :=
  (sectionSpaceHomEquiv p (𝟙 I) K).symm ⟨Limits.prod.lift (fst I K) t, by simp⟩

private theorem productFamily_val {K : SSet.{0}} (t : I ⊗ K ⟶ I) :
    (sectionSpaceHomEquiv p (𝟙 I) K (productFamily t)).val = Limits.prod.lift (fst I K) t :=
  congrArg Subtype.val (Equiv.apply_symm_apply (sectionSpaceHomEquiv p (𝟙 I) K) _)

private def evalSecond (i : Fin 2) : sectionSpace p (𝟙 I) ⟶ I :=
  edgeSectionEvaluation p (𝟙 I) i ≫ pullback.fst _ _ ≫ Limits.prod.snd

private theorem evalSecond_family {K : SSet.{0}} (t : I ⊗ K ⟶ I) (i : Fin 2) :
    productFamily t ≫ evalSecond i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫ stdSimplex.δ i ▷ K ≫ t := by
  have h := congrArg (· ≫ (Limits.prod.snd : I ⨯ I ⟶ I))
    (edgeSectionEvaluation_fst_eq_family p (𝟙 I) i (productFamily t))
  simpa only [evalSecond, Category.assoc, productFamily_val, Limits.prod.lift_snd] using h

private def varyingConstants : I ⟶ sectionSpace p (𝟙 I) := productFamily (snd I I)

private theorem varyingConstants_cocartesian (w : I _⦋0⦌) :
    IsCocartesianEdge p (sectionEdge p (𝟙 I) (varyingConstants.app (op ⦋0⦌) w)) := by
  apply isCocartesianEdge_of_isPullback productPullback
  rw [sectionEdge_vertex, show varyingConstants = productFamily (snd I I) from rfl,
    productFamily_val, Category.assoc, Limits.prod.lift_snd, lift_snd]
  let : InnerFibration (terminal.from I) := (quasicategory_iff_innerFibration I).1 inferInstance
  let : Quasicategory (⊤_ SSet.{0}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact isCocartesianEdge_const (terminal.from I) w

private theorem varyingConstants_range :
    Subcomplex.range varyingConstants ≤ cocartesianEdgeSections p (𝟙 I) := by
  rintro d _ ⟨z, rfl⟩
  change ∀ w : ⦋0⦌ ⟶ d.unop, IsCocartesianEdge p
    (sectionEdge p (𝟙 I) ((sectionSpace p (𝟙 I)).map w.op (varyingConstants.app d z)))
  intro w
  exact ConcreteCategory.congr_hom (varyingConstants.naturality w.op) z ▸
    varyingConstants_cocartesian (I.map w.op z)

private def selectedFamily : I ⟶ cocartesianEdgeSections p (𝟙 I) :=
  Subcomplex.lift varyingConstants varyingConstants_range

private theorem selectedFamily_target :
    selectedFamily ≫ (cocartesianEdgeSections p (𝟙 I)).ι ≫ evalSecond 0 = 𝟙 I := by
  rw [← Category.assoc, show selectedFamily ≫ (cocartesianEdgeSections p (𝟙 I)).ι =
    varyingConstants from Subcomplex.lift_ι _ _, show varyingConstants = productFamily (snd I I) from rfl,
    evalSecond_family, whiskerRight_snd, lift_snd]

-- The monotonicity argument is from `JoinExtensions.lean`.
private theorem noReverseEdge (m : I ⟶ I)
    (h₀ : stdSimplex.δ (1 : Fin 2) ≫ m = stdSimplex.δ (0 : Fin 2))
    (h₁ : stdSimplex.δ (0 : Fin 2) ≫ m = stdSimplex.δ (1 : Fin 2)) : False := by
  let a := stdSimplex.preimage m
  have ha : stdSimplex.map a = m := stdSimplex.map_preimage m
  have a₀ : SimplexCategory.δ (1 : Fin 2) ≫ a = SimplexCategory.δ (0 : Fin 2) :=
    stdSimplex.{0}.map_injective (by rw [Functor.map_comp, ha]; exact h₀)
  have a₁ : SimplexCategory.δ (0 : Fin 2) ≫ a = SimplexCategory.δ (1 : Fin 2) :=
    stdSimplex.{0}.map_injective (by rw [Functor.map_comp, ha]; exact h₁)
  have zero : a.toOrderHom 0 = 1 := congrArg (fun h : ⦋0⦌ ⟶ ⦋1⦌ ↦ h.toOrderHom 0) a₀
  have one : a.toOrderHom 1 = 0 := congrArg (fun h : ⦋0⦌ ⟶ ⦋1⦌ ↦ h.toOrderHom 0) a₁
  have h := a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [zero, one] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

-- The forward edge is present and no edge reverses its two endpoints.
example : ∃ l : I ⟶ cocartesianEdgeSections p (𝟙 I),
    ¬ ∃ r : I ⟶ cocartesianEdgeSections p (𝟙 I),
      stdSimplex.δ (1 : Fin 2) ≫ r = stdSimplex.δ (0 : Fin 2) ≫ l ∧
      stdSimplex.δ (0 : Fin 2) ≫ r = stdSimplex.δ (1 : Fin 2) ≫ l := by
  refine ⟨selectedFamily, ?_⟩
  rintro ⟨r, hr₀, hr₁⟩
  let k := (cocartesianEdgeSections p (𝟙 I)).ι ≫ evalSecond 0
  exact noReverseEdge (r ≫ k)
    (by rw [← Category.assoc, hr₀, Category.assoc, selectedFamily_target, Category.comp_id])
    (by rw [← Category.assoc, hr₁, Category.assoc, selectedFamily_target, Category.comp_id])

example : (monomorphisms SSet.{0}).rlp (cocartesianEdgeSectionSource p (𝟙 I)) :=
  rlp_monomorphisms_cocartesianEdgeSectionSource p projectionCocartesian (𝟙 I)

private def diagonalSection : P ⟶ sectionSpace p (𝟙 I) := productFamily (fst I P)
private def zeroSection : P ⟶ sectionSpace p (𝟙 I) :=
  productFamily (SSet.const (stdSimplex.obj₀Equiv.symm 0))

private theorem diagonal_eval (i : Fin 2) : diagonalSection ≫ evalSecond i = stdSimplex.δ i := by
  rw [diagonalSection, evalSecond_family, whiskerRight_fst, ← Category.assoc, lift_fst]
  rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 P),
    Category.id_comp]

private theorem zero_eval (i : Fin 2) : zeroSection ≫ evalSecond i = stdSimplex.δ (1 : Fin 2) := by
  rw [zeroSection, evalSecond_family, SSet.comp_const, SSet.comp_const]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const, ← Category.comp_id (stdSimplex.δ (1 : Fin 2) : P ⟶ I),
    stdSimplex.yonedaEquiv_δ_comp]
  apply stdSimplex.obj₀Equiv.injective
  rfl

private theorem sameSource : diagonalSection ≫ sourceEval = zeroSection ≫ sourceEval := by
  apply pullback.hom_ext
  · apply Limits.prod.hom_ext
    · let v : P ⟶ I := stdSimplex.δ (1 : Fin 2) ≫ 𝟙 I
      have hpt : (diagonalSection ≫ sourceEval) ≫ pullback.snd p v =
          (zeroSection ≫ sourceEval) ≫ pullback.snd p v := stdSimplex.isTerminalObj₀.hom_ext _ _
      change ((diagonalSection ≫ sourceEval) ≫ pullback.fst p v) ≫ p =
        ((zeroSection ≫ sourceEval) ≫ pullback.fst p v) ≫ p
      simpa only [Category.assoc, pullback.condition] using congrArg (· ≫ v) hpt
    · exact (diagonal_eval 1).trans (zero_eval 1).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

-- On all sections, this lift would give an edge from the diagonal section to
-- the zero section. Target evaluation would send it to the absent edge 1 → 0.
example : ¬ (monomorphisms SSet.{0}).rlp sourceEval := by
  intro h
  let b := boundaryOneOfVertices (SSet.yonedaEquiv diagonalSection) (SSet.yonedaEquiv zeroSection)
  let g := stdSimplex.isTerminalObj₀.from I ≫ zeroSection ≫ sourceEval
  have sq : CommSq b (boundary 1).ι sourceEval g := ⟨by
    apply boundary.hom_ext
    intro i
    rw [← Category.assoc, boundaryOneOfVertices_face, ← Category.assoc, boundary.ι_ι]
    have hi : stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.from I = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    dsimp only [g]
    rw [← Category.assoc, hi, Category.id_comp]
    split_ifs
    · rfl
    · exact sameSource⟩
  obtain ⟨l⟩ := ((h (boundary 1).ι inferInstance).sq_hasLift sq).exists_lift
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ l.l = diagonalSection := by
    have h := congrArg (boundary.ι (1 : Fin 2) ≫ ·) l.fac_left
    rw [← Category.assoc, boundary.ι_ι, boundaryOneOfVertices_face] at h
    exact h
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ l.l = zeroSection := by
    have h := congrArg (boundary.ι (0 : Fin 2) ≫ ·) l.fac_left
    rw [← Category.assoc, boundary.ι_ι, boundaryOneOfVertices_face] at h
    exact h
  exact noReverseEdge (l.l ≫ evalSecond 0)
    (by rw [← Category.assoc, h₀, diagonal_eval]) (by rw [← Category.assoc, h₁, zero_eval])

end

end LeanFormalizations.Quasicategories.CocartesianSectionEvaluationTests
