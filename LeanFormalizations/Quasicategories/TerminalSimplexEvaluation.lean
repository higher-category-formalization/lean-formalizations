module

public import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Evaluation over a standard simplex

Cisinski, *Higher Categories and Homotopical Algebra*, Lemma 4.1.15 and
the simplex step of Theorem 4.1.16 (ii) ⇒ (iii), pp. 142–143.
We identify the last vertex with the right apex of a join. Evaluation
then lifts against every monomorphism, so the strict naturality square
transfers a homotopy inverse at this vertex to the map of section spaces.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory

/-- The last vertex inclusion is right anodyne, including in dimension zero. -/
theorem rightAnodyneExtensions_stdSimplex_lastVertex (n : ℕ) :
    rightAnodyneExtensions (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) :
      (Δ[0] : SSet.{u}) ⟶ Δ[n]) := by
  cases n with
  | zero =>
    have h : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 0)) :
        (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h]
    exact llp_of_isIso rightFibrations _
  | succ n =>
    have h : simplicialJoinInr (Δ[n] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso n 0).hom =
        SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))) := by
      rw [simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro k
      change (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom k = Fin.last (n + 1)
      rw [AugmentedSimplexCategory.inr'_eval]
      apply Fin.ext
      simp
    rw [← h]
    exact rightFibrations.llp.comp_mem _ _
      (rightAnodyneExtensions_simplicialJoinInr_point Δ[n]) (llp_of_isIso _ _)

/-- Restricting sections of a right fibration to the last vertex of a
specified simplex is a trivial Kan fibration onto the chosen pullback. -/
theorem rlp_monomorphisms_pointSectionEvaluation_lastVertex {X Y : SSet.{u}}
    {p : X ⟶ Y} (hp : rightFibrations p) {n : ℕ} (σ : Δ[n] ⟶ Y) :
    (monomorphisms SSet.{u}).rlp
      (pointSectionEvaluation p σ (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)))) :=
  rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne p hp σ _
    (rightAnodyneExtensions_stdSimplex_lastVertex n)

/-- For a right-anodyne point of the indexing shape, a homotopy inverse
on that fiber suffices for a homotopy inverse on sections. -/
theorem hasSimplicialHomotopyInverse_sectionSpacePostcompose_of_rightAnodyne
    {B X X' Y : SSet.{u}} {p : X ⟶ Y} {q : X' ⟶ Y}
    (hp : rightFibrations p) (hq : rightFibrations q)
    (f : X ⟶ X') (hf : f ≫ q = p) (g : B ⟶ Y)
    (i : (Δ[0] : SSet.{u}) ⟶ B) (hi : rightAnodyneExtensions i)
    (h : HasSimplicialHomotopyInverse (vertexFiberMap p q f hf (i ≫ g))) :
    HasSimplicialHomotopyInverse (sectionSpacePostcompose p q f hf g) := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let A : KanHomotopyCategory := ⟨_, kanComplex_sectionSpace_right hp g⟩
  let A' : KanHomotopyCategory := ⟨_, kanComplex_sectionSpace_right hq g⟩
  let D : KanHomotopyCategory := ⟨_, kanComplex_pullback_of_rightFibrations p hp (i ≫ g)⟩
  let D' : KanHomotopyCategory := ⟨_, kanComplex_pullback_of_rightFibrations q hq (i ≫ g)⟩
  let e := classOf (X := A) (Y := D) (pointSectionEvaluation p g i)
  let e' := classOf (X := A') (Y := D') (pointSectionEvaluation q g i)
  let a := classOf (X := A) (Y := A') (sectionSpacePostcompose p q f hf g)
  let b := classOf (X := D) (Y := D') (vertexFiberMap p q f hf (i ≫ g))
  have : IsIso e := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne p hp g i hi))
  have : IsIso e' := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_pointSectionEvaluation_of_rightAnodyne q hq g i hi))
  have : IsIso b := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h
  have sq : a ≫ e' = e ≫ b :=
    congrArg (classOf (X := A) (Y := D'))
      (sectionSpacePostcompose_pointSectionEvaluation p q f hf g i)
  have : IsIso (a ≫ e') := by rw [sq]; infer_instance
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 (IsIso.of_isIso_comp_right a e')

/-- The simplex case of the fiber-to-sections implication uses only the
fiber at the specified last vertex, without hypotheses on the base. -/
theorem hasSimplicialHomotopyInverse_sectionSpacePostcompose_of_lastVertex
    {X X' Y : SSet.{u}} {p : X ⟶ Y} {q : X' ⟶ Y}
    (hp : rightFibrations p) (hq : rightFibrations q)
    (f : X ⟶ X') (hf : f ≫ q = p) {n : ℕ} (σ : Δ[n] ⟶ Y)
    (h : HasSimplicialHomotopyInverse (vertexFiberMap p q f hf
      (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)) ≫ σ))) :
    HasSimplicialHomotopyInverse (sectionSpacePostcompose p q f hf σ) :=
  hasSimplicialHomotopyInverse_sectionSpacePostcompose_of_rightAnodyne hp hq f hf σ _
    (rightAnodyneExtensions_stdSimplex_lastVertex n) h

end LeanFormalizations.Quasicategories
