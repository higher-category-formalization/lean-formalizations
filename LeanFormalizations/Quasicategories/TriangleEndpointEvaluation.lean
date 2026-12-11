module

public import LeanFormalizations.Quasicategories.TriangleSectionFamilies
public import LeanFormalizations.Quasicategories.EdgeTransport

/-!
# Endpoint evaluation of a diagonal section family

The actual families over two consecutive edges of a base triangle can
be glued when they agree at their shared vertex. The section family on
the diagonal inherits exactly the two outer endpoint maps. These
identities are evaluated in the total space, and can be promoted to
identities in the corresponding strict fibers by pullback extensionality.

[HTT triangle argument for transport](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L109-L132)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The endpoint in the total space of a section over a fixed edge. -/
@[expose]
noncomputable def edgeSectionEvaluationToTotal {X Y : SSet.{u}} (p : X ⟶ Y)
    (g : (Δ[1] : SSet.{u}) ⟶ Y) (i : Fin 2) : sectionSpace p g ⟶ X :=
  edgeSectionEvaluation p g i ≫ pullback.fst p (stdSimplex.δ i ≫ g)

private noncomputable def pointInsertion (K : SSet.{u}) :
    K ⟶ (Δ[0] : SSet.{u}) ⊗ K :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)

private theorem pointInsertion_leftInverse (K : SSet.{u}) :
    snd (Δ[0] : SSet.{u}) K ≫ pointInsertion K = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · simp [pointInsertion]

/-- Total-space evaluation on a family is restriction of the uncurried
family along the chosen endpoint. -/
theorem edgeSectionEvaluationToTotal_comp {X Y K : SSet.{u}} (p : X ⟶ Y)
    (g : Δ[1] ⟶ Y) (i : Fin 2) (f : K ⟶ sectionSpace p g) :
    f ≫ edgeSectionEvaluationToTotal p g i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) ≫
        stdSimplex.δ i ▷ K ≫ (sectionSpaceHomEquiv p g K f).val :=
  edgeSectionEvaluation_fst_eq_family p g i f

private theorem vertexZero_cofaces :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
    stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (2 : Fin 3))
  rw [← Functor.map_comp, ← Functor.map_comp, SimplexCategory.δ_comp_δ_self' (by decide)]
  rfl

private theorem vertexTwo_cofaces :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (0 : Fin 3))
  rw [← Functor.map_comp, ← Functor.map_comp,
    SimplexCategory.δ_comp_δ_self' (i := (0 : Fin 2)) (j := 0) (by decide)]
  rfl

/-- Compatible section families on the consecutive edges of a triangle
yield a diagonal section family with their two outer endpoints. -/
theorem exists_diagonalEdgeSection_of_leftFibrations {X Y K : SSet.{u}}
    (p : X ⟶ Y) (hp : leftFibrations p) (g : Δ[2] ⟶ Y) :
    let g₀₁ := stdSimplex.δ (2 : Fin 3) ≫ g
    let g₁₂ := stdSimplex.δ (0 : Fin 3) ≫ g
    let g₀₂ := stdSimplex.δ (1 : Fin 3) ≫ g
    ∀ (a : K ⟶ sectionSpace p g₀₁) (b : K ⟶ sectionSpace p g₁₂),
      a ≫ edgeSectionEvaluationToTotal p g₀₁ 0 = b ≫ edgeSectionEvaluationToTotal p g₁₂ 1 →
      ∃ c : K ⟶ sectionSpace p g₀₂,
        c ≫ edgeSectionEvaluationToTotal p g₀₂ 1 = a ≫ edgeSectionEvaluationToTotal p g₀₁ 1 ∧
        c ≫ edgeSectionEvaluationToTotal p g₀₂ 0 = b ≫ edgeSectionEvaluationToTotal p g₁₂ 0 := by
  intro g₀₁ g₁₂ g₀₂ a b hab
  let A := sectionSpaceHomEquiv p g₀₁ K a
  let B := sectionSpaceHomEquiv p g₁₂ K b
  have hab' : stdSimplex.δ (0 : Fin 2) ▷ K ≫ A.val =
      stdSimplex.δ (1 : Fin 2) ▷ K ≫ B.val := by
    have hU := congrArg (snd Δ[0] K ≫ ·)
      ((edgeSectionEvaluationToTotal_comp p g₀₁ 0 a).symm.trans
        (hab.trans (edgeSectionEvaluationToTotal_comp p g₁₂ 1 b)))
    have hi : snd (Δ[0] : SSet.{u}) K ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0) : K ⟶ Δ[0]) (𝟙 K) =
          𝟙 ((Δ[0] : SSet.{u}) ⊗ K) := pointInsertion_leftInverse K
    simpa only [← Category.assoc (snd Δ[0] K), hi, Category.id_comp] using hU
  obtain ⟨H, hA, hB, hpH⟩ := exists_triangleFamily_of_leftFibrations p hp g
    A.val B.val A.property B.property hab'
  let C : {f : Δ[1] ⊗ K ⟶ X // f ≫ p = fst _ _ ≫ g₀₂} :=
    ⟨stdSimplex.δ (1 : Fin 3) ▷ K ≫ H, by
      rw [Category.assoc, hpH, CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩
  let c := (sectionSpaceHomEquiv p g₀₂ K).symm C
  refine ⟨c, ?_, ?_⟩
  · rw [edgeSectionEvaluationToTotal_comp, edgeSectionEvaluationToTotal_comp,
      Equiv.apply_symm_apply]
    change pointInsertion K ≫ stdSimplex.δ (1 : Fin 2) ▷ K ≫
      stdSimplex.δ (1 : Fin 3) ▷ K ≫ H = pointInsertion K ≫ stdSimplex.δ (1 : Fin 2) ▷ K ≫ A.val
    rw [← comp_whiskerRight_assoc, vertexZero_cofaces, comp_whiskerRight_assoc, hA]
  · rw [edgeSectionEvaluationToTotal_comp, edgeSectionEvaluationToTotal_comp,
      Equiv.apply_symm_apply]
    change pointInsertion K ≫ stdSimplex.δ (0 : Fin 2) ▷ K ≫
      stdSimplex.δ (1 : Fin 3) ▷ K ≫ H = pointInsertion K ≫ stdSimplex.δ (0 : Fin 2) ▷ K ≫ B.val
    rw [← comp_whiskerRight_assoc, vertexTwo_cofaces, comp_whiskerRight_assoc, hB]

end LeanFormalizations.Quasicategories
