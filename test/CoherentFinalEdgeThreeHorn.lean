import test.TerminalEdgeEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

/-!
# Filling the last 3-horn with a coherent final edge

The final edge is supplied by a map from the nerve of the walking
isomorphism. The construction uses only inner horns after gluing in the
inverse triangle and the alternating tetrahedron of that nerve.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.MonoidalCategory MonoidalClosed
open SSet (yonedaEquiv)
open SSet.stdSimplex (yonedaEquiv_δ_comp yonedaEquiv_σ_comp)
open scoped Simplicial

universe u

local notation "δ" => SSet.stdSimplex.δ
local notation "σ" => SSet.stdSimplex.σ

private theorem fillInnerFaces {X : SSet.{u}} [SSet.Quasicategory X]
    {n : ℕ} {i : Fin (n + 2)} (h₀ : 0 < i) (hn : i < Fin.last (n + 1))
    {faces : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{u}) ⟶ X)}
    (hf : SSet.horn.IsCompatible faces) :
    ∃ Q : (Δ[n + 1] : SSet.{u}) ⟶ X, ∀ j hj, δ j ≫ Q = faces j hj := by
  obtain ⟨Q, hQ⟩ := SSet.Quasicategory.hornFilling h₀ hn hf.desc
  exact ⟨Q, fun j hj => by rw [← SSet.horn.ι_ι_assoc i j hj, ← hQ, hf.ι_desc]⟩

private noncomputable abbrev walkingEdge : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso :=
  yonedaEquiv.symm SSet.coherentIso.hom.edge

private noncomputable abbrev walkingInverseTriangle : (Δ[2] : SSet.{u}) ⟶ SSet.coherentIso :=
  yonedaEquiv.symm SSet.coherentIso.homInvId.simplex

private noncomputable abbrev walkingAlternatingTetrahedron :
    (Δ[3] : SSet.{u}) ⟶ SSet.coherentIso :=
  yonedaEquiv.symm (ComposableArrows.mk₃ WalkingIso.iso.hom WalkingIso.iso.inv WalkingIso.iso.hom)

private theorem walkingInverseTriangleFaces :
    δ 1 ≫ walkingInverseTriangle.{u} = σ 0 ≫ δ 1 ≫ walkingEdge.{u} ∧
    δ 2 ≫ walkingInverseTriangle.{u} = walkingEdge.{u} := by
  constructor <;> apply yonedaEquiv.injective <;>
    simp only [yonedaEquiv_δ_comp, yonedaEquiv_σ_comp, Equiv.apply_symm_apply]
  all_goals
    apply (Codiscrete.equivFun (X := ULift.{u} Bool)).injective
    funext k
    fin_cases k <;> rfl

private theorem walkingAlternatingTetrahedronFaces :
    δ 1 ≫ walkingAlternatingTetrahedron.{u} = σ 0 ≫ walkingEdge.{u} ∧
    δ 2 ≫ walkingAlternatingTetrahedron.{u} = σ 1 ≫ walkingEdge.{u} ∧
    δ 3 ≫ walkingAlternatingTetrahedron.{u} = walkingInverseTriangle.{u} := by
  refine ⟨?_, ?_, ?_⟩ <;> apply yonedaEquiv.injective <;>
    simp only [yonedaEquiv_δ_comp, yonedaEquiv_σ_comp, Equiv.apply_symm_apply]
  all_goals
    apply (Codiscrete.equivFun (X := ULift.{u} Bool)).injective
    funext k
    fin_cases k <;> rfl

/-- The finite part of the walking isomorphism needed for the last 3-horn. -/
structure InverseTriangleAndTetrahedron {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) where
  triangle : (Δ[2] : SSet.{u}) ⟶ X
  tetrahedron : (Δ[3] : SSet.{u}) ⟶ X
  triangle_middle : δ 1 ≫ triangle = σ 0 ≫ δ 1 ≫ e
  triangle_last : δ 2 ≫ triangle = e
  tetrahedron_one : δ 1 ≫ tetrahedron = σ 0 ≫ e
  tetrahedron_two : δ 2 ≫ tetrahedron = σ 1 ≫ e
  tetrahedron_three : δ 3 ≫ tetrahedron = triangle

/-- A coherent extension of an edge provides the finite face data. -/
noncomputable def inverseTriangleAndTetrahedronOfCoherentIso {X : SSet.{u}}
    (g : SSet.coherentIso.{u} ⟶ X) :
    InverseTriangleAndTetrahedron (SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge ≫ g) where
  triangle := walkingInverseTriangle ≫ g
  tetrahedron := walkingAlternatingTetrahedron ≫ g
  triangle_middle := by
    simpa only [Category.assoc] using congrArg (· ≫ g) walkingInverseTriangleFaces.1
  triangle_last := by
    simpa only [Category.assoc] using congrArg (· ≫ g) walkingInverseTriangleFaces.2
  tetrahedron_one := by
    simpa only [Category.assoc] using congrArg (· ≫ g) walkingAlternatingTetrahedronFaces.1
  tetrahedron_two := by
    simpa only [Category.assoc] using congrArg (· ≫ g) walkingAlternatingTetrahedronFaces.2.1
  tetrahedron_three := by
    simpa only [Category.assoc] using congrArg (· ≫ g) walkingAlternatingTetrahedronFaces.2.2

/-- The two inner horns of index one add the vertex patterns
`a,b,c,b` and `a,b,c,b,c` to a triangle `a,b,c`. -/
private theorem extendTriangleAlongInverse {X : SSet.{u}} [SSet.Quasicategory X]
    {e : (Δ[1] : SSet.{u}) ⟶ X} (data : InverseTriangleAndTetrahedron e)
    (T : (Δ[2] : SSet.{u}) ⟶ X) (hu : δ 0 ≫ T = e) :
    ∃ (Q : (Δ[3] : SSet.{u}) ⟶ X) (W : (Δ[4] : SSet.{u}) ⟶ X),
      δ 0 ≫ Q = data.triangle ∧
      δ 3 ≫ Q = T ∧
      δ 0 ≫ W = data.tetrahedron ∧
      δ 2 ≫ W = σ 1 ≫ T ∧ δ 3 ≫ W = σ 2 ≫ T ∧ δ 4 ≫ W = Q := by
  let L := data.triangle
  let A := data.tetrahedron
  have hL₁ : δ 1 ≫ L = σ 0 ≫ δ 1 ≫ δ 0 ≫ T := hu.symm ▸ data.triangle_middle
  have hL₂ : δ 2 ≫ L = δ 0 ≫ T := data.triangle_last.trans hu.symm
  have hA₁ : δ 1 ≫ A = σ 0 ≫ δ 0 ≫ T := hu.symm ▸ data.tetrahedron_one
  have hA₂ : δ 2 ≫ A = σ 1 ≫ δ 0 ≫ T := hu.symm ▸ data.tetrahedron_two
  have hA₃ : δ 3 ≫ A = L := data.tetrahedron_three
  let horn := SSet.horn₃₁.desc L (σ 1 ≫ δ 2 ≫ T) T hL₂ (by
    calc
      δ 1 ≫ L = σ 0 ≫ δ 1 ≫ δ 0 ≫ T := hL₁
      _ = σ 0 ≫ δ 0 ≫ δ 2 ≫ T := congrArg (σ 0 ≫ ·)
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 1) (by decide) T).symm
      _ = δ 0 ≫ σ 1 ≫ δ 2 ≫ T :=
        (SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 0) (j := 0) (by decide) (δ 2 ≫ T)).symm)
    (SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 1) (δ 2 ≫ T))
  obtain ⟨Q, hQ⟩ := SSet.Quasicategory.hornFilling (i := 1) (by decide) (by decide) horn
  have hQ₀ : δ 0 ≫ Q = L := by
    rw [← SSet.horn.ι_ι_assoc 1 0 (by decide), ← hQ]
    exact SSet.horn₃₁.ι₀_desc ..
  have hQ₂ : δ 2 ≫ Q = σ 1 ≫ δ 2 ≫ T := by
    rw [← SSet.horn.ι_ι_assoc 1 2 (by decide), ← hQ]
    exact SSet.horn₃₁.ι₂_desc ..
  have hQ₃ : δ 3 ≫ Q = T := by
    rw [← SSet.horn.ι_ι_assoc 1 3 (by decide), ← hQ]
    exact SSet.horn₃₁.ι₃_desc ..
  let faces (j : Fin 5) (_ : j ≠ 1) : (Δ[3] : SSet.{u}) ⟶ X :=
    if j = 0 then A else if j = 2 then σ 1 ≫ T else if j = 3 then σ 2 ≫ T else Q
  have hFaces : SSet.horn.IsCompatible faces := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> try contradiction
    · change δ 1 ≫ A = δ 0 ≫ σ 1 ≫ T
      rw [hA₁]
      exact (SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 0) (j := 0) (by decide) T).symm
    · change δ 2 ≫ A = δ 0 ≫ σ 2 ≫ T
      rw [hA₂]
      exact (SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 0) (j := 1) (by decide) T).symm
    · change δ 3 ≫ A = δ 0 ≫ Q
      rw [hA₃, hQ₀]
    · change δ 2 ≫ σ 1 ≫ T = δ 2 ≫ σ 2 ≫ T
      exact (SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 1) T).trans
        (SSet.stdSimplex.δ_comp_σ_self_assoc (i := 2) T).symm
    · change δ 3 ≫ σ 1 ≫ T = δ 2 ≫ Q
      rw [hQ₂]
      exact SSet.stdSimplex.δ_comp_σ_of_gt_assoc (i := 2) (j := 1) (by decide) T
    · change δ 3 ≫ σ 2 ≫ T = δ 3 ≫ Q
      rw [hQ₃]
      exact SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 2) T
  obtain ⟨W, hW⟩ := fillInnerFaces (i := 1) (by decide) (by decide) hFaces
  exact ⟨Q, W, hQ₀, hQ₃, hW 0 (by decide), hW 2 (by decide),
    hW 3 (by decide), hW 4 (by decide)⟩

/-- The final edge (vertices 2 and 3) in the last 3-horn, through its face 023. -/
abbrev lastThreeHornFinalEdge : (Δ[1] : SSet.{u}) ⟶ Λ[3, (3 : Fin 4)] :=
  δ 0 ≫ SSet.horn.ι 3 1 (by decide)

/-- The specified inverse triangle and tetrahedron suffice to fill the last 3-horn. -/
theorem fillLastThreeHornOfInverseTriangleAndTetrahedron {X : SSet.{u}} [SSet.Quasicategory X]
    (f : (Λ[3, (3 : Fin 4)] : SSet.{u}) ⟶ X)
    (data : InverseTriangleAndTetrahedron (lastThreeHornFinalEdge ≫ f)) :
    ∃ V : (Δ[3] : SSet.{u}) ⟶ X, Λ[3, (3 : Fin 4)].ι ≫ V = f := by
  let T₁₂₃ := SSet.horn.ι 3 0 (by decide) ≫ f
  let T₀₂₃ := SSet.horn.ι 3 1 (by decide) ≫ f
  let T₀₁₃ := SSet.horn.ι 3 2 (by decide) ≫ f
  have compatible := SSet.horn.IsCompatible.of_hom f
  have h₂₃ : δ 0 ≫ T₁₂₃ = δ 0 ≫ T₀₂₃ :=
    compatible.δ_pred_comp 0 1 (by decide) (by decide) (by decide)
  have h₁₃ : δ 1 ≫ T₁₂₃ = δ 0 ≫ T₀₁₃ :=
    compatible.δ_pred_comp 0 2 (by decide) (by decide) (by decide)
  have h₀₃ : δ 1 ≫ T₀₂₃ = δ 1 ≫ T₀₁₃ :=
    compatible.δ_pred_comp 1 2 (by decide) (by decide) (by decide)
  have hu : δ 0 ≫ T₀₂₃ = lastThreeHornFinalEdge ≫ f :=
    (Category.assoc _ _ _).symm
  obtain ⟨Q₀, W₀, hQ₀₀, hQ₀₃, hW₀₀, hW₀₂, hW₀₃, hW₀₄⟩ :=
    extendTriangleAlongInverse data T₀₂₃ hu
  obtain ⟨Q₁, W₁, hQ₁₀, hQ₁₃, hW₁₀, hW₁₂, hW₁₃, hW₁₄⟩ :=
    extendTriangleAlongInverse data T₁₂₃ (h₂₃.trans hu)
  let horn := SSet.horn₃₂.desc (δ 1 ≫ Q₁) (δ 1 ≫ Q₀) T₀₁₃ (by
    calc
      δ 2 ≫ δ 1 ≫ Q₀ = δ 1 ≫ δ 3 ≫ Q₀ :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 2) (by decide) Q₀).symm
      _ = δ 1 ≫ T₀₁₃ := by rw [hQ₀₃, h₀₃])
    (by
      calc
        δ 2 ≫ δ 1 ≫ Q₁ = δ 1 ≫ δ 3 ≫ Q₁ :=
          (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 2) (by decide) Q₁).symm
        _ = δ 0 ≫ T₀₁₃ := by rw [hQ₁₃, h₁₃])
    (by
      calc
        δ 0 ≫ δ 1 ≫ Q₁ = δ 0 ≫ δ 0 ≫ Q₁ :=
          SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 0) (by decide) Q₁
        _ = δ 0 ≫ δ 0 ≫ Q₀ := by rw [hQ₁₀, hQ₀₀]
        _ = δ 0 ≫ δ 1 ≫ Q₀ :=
          (SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 0) (by decide) Q₀).symm)
  obtain ⟨Q, hQ⟩ := SSet.Quasicategory.hornFilling (i := 2) (by decide) (by decide) horn
  have hQ₀ : δ 0 ≫ Q = δ 1 ≫ Q₁ := by
    rw [← SSet.horn.ι_ι_assoc 2 0 (by decide), ← hQ]
    exact SSet.horn₃₂.ι₀_desc ..
  have hQ₁ : δ 1 ≫ Q = δ 1 ≫ Q₀ := by
    rw [← SSet.horn.ι_ι_assoc 2 1 (by decide), ← hQ]
    exact SSet.horn₃₂.ι₁_desc ..
  have hQ₃ : δ 3 ≫ Q = T₀₁₃ := by
    rw [← SSet.horn.ι_ι_assoc 2 3 (by decide), ← hQ]
    exact SSet.horn₃₂.ι₃_desc ..
  let faces (j : Fin 5) (_ : j ≠ 2) : (Δ[3] : SSet.{u}) ⟶ X :=
    if j = 0 then δ 1 ≫ W₁ else if j = 1 then δ 1 ≫ W₀ else if j = 3 then σ 2 ≫ T₀₁₃ else Q
  have hFaces : SSet.horn.IsCompatible faces := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> try contradiction
    · change δ 0 ≫ δ 1 ≫ W₁ = δ 0 ≫ δ 1 ≫ W₀
      calc
        δ 0 ≫ δ 1 ≫ W₁ = δ 0 ≫ δ 0 ≫ W₁ :=
          SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 0) (by decide) W₁
        _ = δ 0 ≫ δ 0 ≫ W₀ := by rw [hW₁₀, hW₀₀]
        _ = δ 0 ≫ δ 1 ≫ W₀ :=
          (SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 0) (by decide) W₀).symm
    · change δ 2 ≫ δ 1 ≫ W₁ = δ 0 ≫ σ 2 ≫ T₀₁₃
      calc
        δ 2 ≫ δ 1 ≫ W₁ = δ 1 ≫ δ 3 ≫ W₁ :=
          (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 2) (by decide) W₁).symm
        _ = δ 1 ≫ σ 2 ≫ T₁₂₃ := by rw [hW₁₃]
        _ = σ 1 ≫ δ 1 ≫ T₁₂₃ :=
          SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 1) (j := 1) (by decide) T₁₂₃
        _ = σ 1 ≫ δ 0 ≫ T₀₁₃ := by rw [h₁₃]
        _ = δ 0 ≫ σ 2 ≫ T₀₁₃ :=
          (SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 0) (j := 1) (by decide) T₀₁₃).symm
    · change δ 3 ≫ δ 1 ≫ W₁ = δ 0 ≫ Q
      calc
        δ 3 ≫ δ 1 ≫ W₁ = δ 1 ≫ δ 4 ≫ W₁ :=
          (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 3) (by decide) W₁).symm
        _ = δ 0 ≫ Q := by rw [hW₁₄, hQ₀]
    · change δ 2 ≫ δ 1 ≫ W₀ = δ 1 ≫ σ 2 ≫ T₀₁₃
      calc
        δ 2 ≫ δ 1 ≫ W₀ = δ 1 ≫ δ 3 ≫ W₀ :=
          (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 2) (by decide) W₀).symm
        _ = δ 1 ≫ σ 2 ≫ T₀₂₃ := by rw [hW₀₃]
        _ = σ 1 ≫ δ 1 ≫ T₀₂₃ :=
          SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 1) (j := 1) (by decide) T₀₂₃
        _ = σ 1 ≫ δ 1 ≫ T₀₁₃ := by rw [h₀₃]
        _ = δ 1 ≫ σ 2 ≫ T₀₁₃ :=
          (SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 1) (j := 1) (by decide) T₀₁₃).symm
    · change δ 3 ≫ δ 1 ≫ W₀ = δ 1 ≫ Q
      calc
        δ 3 ≫ δ 1 ≫ W₀ = δ 1 ≫ δ 4 ≫ W₀ :=
          (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 3) (by decide) W₀).symm
        _ = δ 1 ≫ Q := by rw [hW₀₄, hQ₁]
    · change δ 3 ≫ σ 2 ≫ T₀₁₃ = δ 3 ≫ Q
      rw [hQ₃]
      exact SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 2) T₀₁₃
  obtain ⟨Z, hZ⟩ := fillInnerFaces (i := 2) (by decide) (by decide) hFaces
  refine ⟨δ 2 ≫ Z, ?_⟩
  apply SSet.horn.hom_ext'
  intro j hj
  rw [SSet.horn.ι_ι_assoc]
  fin_cases j <;> try contradiction
  · calc
      δ 0 ≫ δ 2 ≫ Z = δ 1 ≫ δ 0 ≫ Z :=
        SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 1) (by decide) Z
      _ = δ 1 ≫ δ 1 ≫ W₁ := congrArg (δ 1 ≫ ·) (hZ 0 (by decide))
      _ = δ 1 ≫ δ 2 ≫ W₁ :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 1) (by decide) W₁).symm
      _ = δ 1 ≫ σ 1 ≫ T₁₂₃ := by rw [hW₁₂]
      _ = T₁₂₃ := SSet.stdSimplex.δ_comp_σ_self_assoc (i := 1) T₁₂₃
  · calc
      δ 1 ≫ δ 2 ≫ Z = δ 1 ≫ δ 1 ≫ Z :=
        SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 1) (by decide) Z
      _ = δ 1 ≫ δ 1 ≫ W₀ := congrArg (δ 1 ≫ ·) (hZ 1 (by decide))
      _ = δ 1 ≫ δ 2 ≫ W₀ :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 1) (by decide) W₀).symm
      _ = δ 1 ≫ σ 1 ≫ T₀₂₃ := by rw [hW₀₂]
      _ = T₀₂₃ := SSet.stdSimplex.δ_comp_σ_self_assoc (i := 1) T₀₂₃
  · calc
      δ 2 ≫ δ 2 ≫ Z = δ 2 ≫ δ 3 ≫ Z :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 2) (j := 2) (by decide) Z).symm
      _ = δ 2 ≫ σ 2 ≫ T₀₁₃ := congrArg (δ 2 ≫ ·) (hZ 3 (by decide))
      _ = T₀₁₃ := SSet.stdSimplex.δ_comp_σ_self_assoc (i := 2) T₀₁₃

/-- A coherent extension of the final edge suffices to fill the last 3-horn. -/
theorem fillLastThreeHornOfCoherentFinalEdge {X : SSet.{u}} [SSet.Quasicategory X]
    (f : (Λ[3, (3 : Fin 4)] : SSet.{u}) ⟶ X) (g : SSet.coherentIso.{u} ⟶ X)
    (h : lastThreeHornFinalEdge ≫ f = SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge ≫ g) :
    ∃ V : (Δ[3] : SSet.{u}) ⟶ X, Λ[3, (3 : Fin 4)].ι ≫ V = f :=
  fillLastThreeHornOfInverseTriangleAndTetrahedron f
    (h.symm ▸ inverseTriangleAndTetrahedronOfCoherentIso g)

theorem relativeSectionsFillLastThreeHornOfCoherentFinalEdge {A D E : SSet.{u}} (p : E ⟶ D)
    (hp : LeftFibrationLifting p ∨ RightFibrationLifting p) (a : A ⟶ D)
    (f : (Λ[3, (3 : Fin 4)] : SSet.{u}) ⟶ relativeSections p a)
    (g : SSet.coherentIso.{u} ⟶ relativeSections p a)
    (h : lastThreeHornFinalEdge ≫ f = SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge ≫ g) :
    ∃ V : (Δ[3] : SSet.{u}) ⟶ relativeSections p a, Λ[3, (3 : Fin 4)].ι ≫ V = f := by
  have := (relativeSectionsOneSidedQuasicategoryAndHomotopyIsos p hp a).1
  exact fillLastThreeHornOfCoherentFinalEdge f g h

#print axioms fillLastThreeHornOfInverseTriangleAndTetrahedron
#print axioms fillLastThreeHornOfCoherentFinalEdge
#print axioms relativeSectionsFillLastThreeHornOfCoherentFinalEdge

end HCF.RelativeSectionRestriction
