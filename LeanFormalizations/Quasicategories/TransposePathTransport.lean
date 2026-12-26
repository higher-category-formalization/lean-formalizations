module

public import LeanFormalizations.Quasicategories.EdgeTransport
public import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
public import LeanFormalizations.Quasicategories.SimplicialSquareGluing
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.Cofinality
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Right-unit transport of paths between transpose homotopies

[A2 §§2–3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
compares two paths in the family of paths from ψ(φ(k)) to k. Moving k
along r moves both endpoints. We construct the cancellation square from the
specified prefix triangle and the specified composite with r. Evaluation on
sections then compares the entire spaces of paths between the two lifts.

This calculation takes simplicial transpose maps and their homotopies as
inputs. Constructing them from triangle data and comparing their prisms
with the joint tetrahedra remain separate.

The horn steps use Mathlib’s [horn diagrams](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L341-L380)
by Joël Riou and Nick Ward. Compare Joël Riou’s [truncated filling argument](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncatedQuasicategory.lean).
Both are under Apache-2.0. Here the 3-simplex itself is retained.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.TransposePathTransport

open SSet SimplicialSquareGluing

noncomputable section

variable {K L : SSet.{u}}

/-- Two adjacent specified triangles on 012 and 123 admit an actual
tetrahedron. Its other faces form a square with the same long diagonal. -/
theorem cancel [K.KanComplex] (a b : Δ[2] ⟶ K)
    (h : stdSimplex.δ 0 ≫ a = stdSimplex.δ 2 ≫ b) :
    ∃ (d : Δ[3] ⟶ K) (w : Δ[1] ⊗ Δ[1] ⟶ K),
      stdSimplex.δ 3 ≫ d = a ∧ stdSimplex.δ 0 ≫ d = b ∧
      triangle10 ≫ w = stdSimplex.δ 1 ≫ d ∧
      triangle01 ≫ w = stdSimplex.δ 2 ≫ d ∧
      SSet.ι₀ ≫ w = stdSimplex.δ 1 ≫ a ∧
      SSet.ι₁ ≫ w = stdSimplex.δ 1 ≫ b ∧
      leftCylinderEndpoint 0 Δ[1] ≫ w = stdSimplex.δ 2 ≫ a ∧
      leftCylinderEndpoint 1 Δ[1] ≫ w = stdSimplex.δ 0 ≫ b := by
  have h' : stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ a =
      stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ b := by
    rw [← dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 0) (i := 0), h,
      dsimp% stdSimplex.δ_comp_δ_assoc (n := 0) (i := 0) (j := 1) (by simp)]
  obtain ⟨p, hp, hq⟩ := horn₂₁.isPushout.exists_desc _ _ h'
  obtain ⟨c, hc⟩ := Quasicategory.hornFilling (by simp) (by simp) p
  have h₂ : stdSimplex.δ 2 ≫ c = stdSimplex.δ 1 ≫ a := by simp [← hp, hc]
  have h₀ : stdSimplex.δ 0 ≫ c = stdSimplex.δ 0 ≫ b := by simp [← hq, hc]
  obtain ⟨q, h₀', h₁', h₃'⟩ := horn₃₂.exists_desc b c a h₂ h.symm h₀.symm
  obtain ⟨d, hd⟩ := Quasicategory.hornFilling (by simp) (by simp) q
  have hb : stdSimplex.δ 0 ≫ d = b := by simp [← h₀', hd]
  have hc' : stdSimplex.δ 1 ≫ d = c := by simp [← h₁', hd]
  have ha : stdSimplex.δ 3 ≫ d = a := by simp [← h₃', hd]
  have same : stdSimplex.δ 1 ≫ c = stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ d := by
    rw [← hc', dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 1) (i := 1)]
  refine ⟨d, glue _ _ same, ha, hb, (triangle10_glue _ _ same).trans hc'.symm,
    triangle01_glue _ _ same, (horizontal0_glue _ _ same).trans h₂, ?_, ?_,
    (vertical1_glue _ _ same).trans h₀⟩
  · rw [horizontal1_glue, dsimp% stdSimplex.δ_comp_δ_assoc (n := 1) (i := 0) (j := 1)
      (by simp), hb]
  · rw [vertical0_glue, dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 1) (i := 2), ha]

variable {X Y : SSet.{u}} (p : X ⟶ Y) (g : Δ[1] ⟶ Y)

/-- Lift the entire edge as a point of the existing section space. -/
def sectionPoint (f : Δ[1] ⟶ X) (hf : f ≫ p = g) : Δ[0] ⟶ sectionSpace p g :=
  (sectionSpaceHomEquiv p g Δ[0]).symm ⟨fst _ _ ≫ f, by rw [Category.assoc, hf]⟩

/-- Forgetting the fiber label after evaluation gives literal restriction. -/
theorem sectionPoint_eval (f : Δ[1] ⟶ X) (hf : f ≫ p = g) (i : Fin 2) :
    sectionPoint p g f hf ≫ edgeSectionEvaluation p g i ≫ pullback.fst _ _ =
      stdSimplex.δ i ≫ f := by
  rw [edgeSectionEvaluation_fst_eq_family, sectionPoint, Equiv.apply_symm_apply]
  dsimp only
  rw [← Category.assoc (stdSimplex.δ i ▷ _), CartesianMonoidalCategory.whiskerRight_fst,
    ← Category.assoc, ← Category.assoc, CartesianMonoidalCategory.lift_fst]
  rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const _) (𝟙 _), Category.id_comp]

/-- The two comparison maps are postcomposition on paths by evaluation at
the ends of the *same* lifted edge. Index 1 is the source, index 0 the target. -/
theorem eval_paths [Fibration p] (z w : Δ[0] ⟶ sectionSpace p g) (i : Fin 2) :
    HasSimplicialHomotopyInverse
      (cylinderMappingFiberMap (edgeSectionEvaluation p g i)
        (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)) := by
  have hp : (leftFibrations ⊓ rightFibrations) p := by
    rw [← kanFibrations_eq_left_inf_right]
    exact (HomotopicalAlgebra.fibration_iff _).mp inferInstance
  let : (sectionSpace p g).KanComplex := kanComplex_sectionSpace_right hp.2 g
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  let : (pullback p (stdSimplex.δ i ≫ g)).KanComplex :=
    kanComplex_pullback_of_leftFibrations p hp.1 _
  apply hasSimplicialHomotopyInverse_cylinderMappingFiberMap
  apply categoricalEquivalence_of_rlp_monomorphisms
  fin_cases i
  · exact rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations p hp.2 g
  · exact rlp_monomorphisms_edgeSectionEvaluation_source p hp.1 g

/-- The arrow-valued form of a simplicial homotopy. -/
def family {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    X ⟶ (ihom Δ[1]).obj Y :=
  curry ((β_ _ _).hom ≫ H.h)

theorem family_endpoints {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    family H ≫ arrowEndpoint Y 0 = f ∧ family H ≫ arrowEndpoint Y 1 = g := by
  unfold family
  rw [curry_arrowEndpoint, curry_arrowEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint,
    ← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc, Category.assoc,
    ← Category.assoc (β_ _ _).hom, SymmetricCategory.symmetry,
    Category.id_comp]
  exact ⟨H.h₀, H.h₁⟩

/-- Regard a path as an arrow-valued point. -/
abbrev point (f : Δ[1] ⟶ K) : Δ[0] ⟶ (ihom Δ[1]).obj K :=
  curry (fst _ _ ≫ f)

private theorem point_zero (w : Δ[1] ⊗ Δ[1] ⟶ K) :
    stdSimplex.δ 1 ≫ curry w = point (SSet.ι₀ ≫ w) := by
  rw [← curry_natural_left, point, ← Category.assoc]
  congr 2
  apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_one_eq_const]

private theorem point_one (w : Δ[1] ⊗ Δ[1] ⟶ K) :
    stdSimplex.δ 0 ≫ curry w = point (SSet.ι₁ ≫ w) := by
  rw [← curry_natural_left, point, ← Category.assoc]
  congr 2
  apply CartesianMonoidalCategory.hom_ext <;> simp [stdSimplex.δ_zero_eq_const]

variable (φ : K ⟶ L) (ψ : L ⟶ K) (r : Δ[1] ⟶ K)

/-- The two moving endpoints of the path family H along r. -/
abbrev endpoints : Δ[1] ⟶ K ⊗ K := lift (r ≫ φ ≫ ψ) r

/-- The actual strict space of sections of H over r. -/
abbrev overUnit := sectionSpace (arrowEndpoints K) (endpoints φ ψ r)

/-- Evaluate a section at one of the ends and read off the underlying path. -/
abbrev value (z : Δ[0] ⟶ overUnit φ ψ r) (i : Fin 2) :
    Δ[0] ⟶ (ihom Δ[1]).obj K :=
  z ≫ edgeSectionEvaluation (arrowEndpoints K) (endpoints φ ψ r) i ≫ pullback.fst _ _

/-- The underlying path determines the point in the specified endpoint fiber. -/
theorem value_eq_iff (z w : Δ[0] ⟶ overUnit φ ψ r) (i : Fin 2) :
    value φ ψ r z i = value φ ψ r w i ↔
      z ≫ edgeSectionEvaluation (arrowEndpoints K) (endpoints φ ψ r) i =
      w ≫ edgeSectionEvaluation (arrowEndpoints K) (endpoints φ ψ r) i := by
  constructor
  · intro h
    apply pullback.hom_ext
    · simpa only [Category.assoc] using h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro h
    rw [value, value, ← Category.assoc, h, Category.assoc]

/-- The first path transports by dependent application of σ. The second
transports by cancelling the prefix φr of the prescribed ρ(ℓ) against the
moving source. The two evaluation maps on *paths between these sections*
are simplicial homotopy equivalences. Their targets retain the specified
values in H at s (index 1) and at e (index 0).

Here a presents φr followed by α and b presents ψα followed by r. -/
theorem transport [K.KanComplex] (σ : SSet.Homotopy (φ ≫ ψ) (𝟙 K))
    (ρ : SSet.Homotopy (ψ ≫ φ) (𝟙 L)) (ℓ : Δ[0] ⟶ L)
    (hr : stdSimplex.δ 1 ≫ r = ℓ ≫ ψ) (α : Δ[1] ⟶ L)
    (a : Δ[2] ⟶ L) (b : Δ[2] ⟶ K)
    (ha₂ : stdSimplex.δ 2 ≫ a = r ≫ φ) (ha₀ : stdSimplex.δ 0 ≫ a = α)
    (ha₁ : point (stdSimplex.δ 1 ≫ a) = ℓ ≫ family ρ)
    (hb₂ : stdSimplex.δ 2 ≫ b = α ≫ ψ) (hb₀ : stdSimplex.δ 0 ≫ b = r) :
    ∃ z w : Δ[0] ⟶ overUnit φ ψ r,
      value φ ψ r z 1 = ℓ ≫ ψ ≫ family σ ∧
      value φ ψ r w 1 = ℓ ≫ family ρ ≫ (ihom Δ[1]).map ψ ∧
      value φ ψ r z 0 = stdSimplex.δ 0 ≫ r ≫ family σ ∧
      value φ ψ r w 0 = point (stdSimplex.δ 1 ≫ b) ∧
      ∀ i : Fin 2, HasSimplicialHomotopyInverse
        (cylinderMappingFiberMap (edgeSectionEvaluation (arrowEndpoints K)
          (endpoints φ ψ r) i) (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)) := by
  obtain ⟨_, W, _, _, _, _, W₀, W₁, W₂, W₃⟩ := cancel (a ≫ ψ) b
    (by rw [← Category.assoc, ha₀, hb₂])
  have hσ : (r ≫ family σ) ≫ arrowEndpoints K = endpoints φ ψ r := by
    rw [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.comp_lift,
      (family_endpoints σ).1, (family_endpoints σ).2, CartesianMonoidalCategory.comp_lift,
      Category.comp_id]
  have hW : curry W ≫ arrowEndpoints K = endpoints φ ψ r := by
    rw [arrowEndpoints, CartesianMonoidalCategory.comp_lift, curry_arrowEndpoint,
      curry_arrowEndpoint, W₂, W₃, ← Category.assoc, ha₂, hb₀, Category.assoc]
  let z := sectionPoint _ _ _ hσ
  let w := sectionPoint _ _ _ hW
  let : Fibration (arrowEndpoints K) := fibration_arrowEndpoints K
  refine ⟨z, w, ?_, ?_, ?_, ?_, eval_paths _ _ z w⟩
  · unfold value z
    rw [sectionPoint_eval, ← Category.assoc, hr, Category.assoc]
  · unfold value w
    rw [sectionPoint_eval, point_zero, W₀, ← Category.assoc,
      ← Category.assoc ℓ, ← ha₁, point, point, ← curry_natural_right]
    simp only [Category.assoc]
  · unfold value z
    rw [sectionPoint_eval]
  · unfold value w
    rw [sectionPoint_eval, point_one, W₁]

end

end LeanFormalizations.Quasicategories.TransposePathTransport
