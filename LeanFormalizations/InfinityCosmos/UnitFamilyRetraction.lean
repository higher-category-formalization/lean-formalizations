module

public import LeanFormalizations.InfinityCosmos.EligibleAdjunctionRepresentatives
public import LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import all LeanFormalizations.InfinityCosmos.VaryingTriangleBoundary
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Recover unit families from transposes at a fixed counit

For [A2 lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
use the left triangle of *Elements* Definition 2.1.1. Both composition
choices may be made just over the parameter, without extending them to
the whole mapping spaces. The two 023 faces have the same spine.

Mathlib's [horn diagrams](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean)
are by Joël Riou and Nick Ward (Apache-2.0).
-/

public section

open CategoryTheory SimplicialCategory SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose.UnitFamily

open HomotopyTwoCategory Quasicategories

noncomputable section

variable {T : SSet.{v}}

private theorem extend {Q : SSet.{v}} [Q.Quasicategory] (a b c : Δ[2] ⊗ T ⟶ Q)
    (h₁₂ : stdSimplex.δ 2 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ c)
    (h₁₃ : stdSimplex.δ 1 ▷ T ≫ a = stdSimplex.δ 0 ▷ T ≫ b)
    (h₀₁ : stdSimplex.δ 2 ▷ T ≫ b = stdSimplex.δ 2 ▷ T ≫ c) :
    ∃ D : Δ[3] ⊗ T ⟶ Q, stdSimplex.δ 0 ▷ T ≫ D = a ∧
      stdSimplex.δ 2 ▷ T ≫ D = b ∧ stdSimplex.δ 3 ▷ T ≫ D = c := by
  obtain ⟨h, ha, hb, hc⟩ := horn₃₁.exists_desc (transpose a) (transpose b) (transpose c)
    (by rw [transpose_pre, transpose_pre, h₁₂])
    (by rw [transpose_pre, transpose_pre, h₁₃])
    (by rw [transpose_pre, transpose_pre, h₀₁])
  obtain ⟨w, hw⟩ := Quasicategory.hornFilling (by decide) (by decide) h
  have side (i : Fin 4) (hi : i ≠ 1) (t : Δ[2] ⊗ T ⟶ Q)
      (e : horn.ι 1 i hi ≫ h = transpose t) :
      stdSimplex.δ i ▷ T ≫ (β_ Δ[3] T).hom ≫ uncurry w = t := by
    rw [hw, ← Category.assoc, horn.ι_ι] at e
    rw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, e,
      transpose, uncurry_curry, SymmetricCategory.symmetry_assoc]
  exact ⟨_, side 0 (by decide) a ha, side 2 (by decide) b hb, side 3 (by decide) c hc⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (β : LeftFiller f g η ε) (h : T ⟶ unitMappingFiber f g)

local notation "G" => eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X
local notation "F" => eHomWhiskerRight (C := C) SSet (f : X ⟶ Y) X
local notation "B" => eHomWhiskerLeft (C := C) SSet X (g : Y ⟶ X)
local notation "A" => eHomWhiskerLeft (C := C) SSet X (f : X ⟶ Y)

/-- Compare η followed by fgh with h followed by ηfg. -/
def square (i j : Fin 2) : Δ[2] ⊗ T ⟶ sHom X X :=
  lift (stdSimplex.σ i ▷ T ≫ fixed T η) (stdSimplex.σ j ▷ T ≫ run h) ≫ sHomComp X X X

private theorem sides :
    stdSimplex.δ 2 ▷ T ≫ square f g η h 1 0 = fixed T η ∧
    stdSimplex.δ 0 ▷ T ≫ square f g η h 1 0 = run h ≫ G ≫ F ∧
    stdSimplex.δ 2 ▷ T ≫ square f g η h 0 1 = run h ∧
    stdSimplex.δ 0 ▷ T ≫ square f g η h 0 1 = fixed T η ≫ A ≫ B ∧
    stdSimplex.δ 1 ▷ T ≫ square f g η h 1 0 =
      stdSimplex.δ 1 ▷ T ≫ square f g η h 0 1 := by
  have k := (cylinderMappingFiberHomEquiv _ _ h).property
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [square, CartesianMonoidalCategory.comp_lift_assoc, repeat₂, repeat_src _ k.1,
      post]
    erw [eHomWhiskerLeft_id, Category.comp_id]
  · rw [square, CartesianMonoidalCategory.comp_lift_assoc, repeat₀, repeat_tgt _ (fixed_end _ _)]
    refine (precomp (f ≫ g) _).trans ?_
    exact congrArg (run h ≫ ·) (eHomWhiskerRight_comp (C := C) SSet (f : X ⟶ Y) (g : Y ⟶ X) X)
  · rw [square, CartesianMonoidalCategory.comp_lift_assoc, repeat₂,
      repeat_src _ (fixed_start _ _), precomp]
    erw [eHomWhiskerRight_id, Category.comp_id]
  · rw [square, CartesianMonoidalCategory.comp_lift_assoc, repeat₀, repeat_tgt _ k.2]
    refine (post _ (f ≫ g)).trans ?_
    exact congrArg (fixed T η ≫ ·) (eHomWhiskerLeft_comp SSet X (f : X ⟶ Y) (g : Y ⟶ X))
  · rw [square, square, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁, repeat₁, repeat₁]

local notation "q" => fixed T (rightSecond f g ε)

variable (m : Composite (run h ≫ eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X)
    (fixed T (rightSecond f g ε)) (V Y X g) (V Y X g))
  (n : Composite (fixed T η) (run m.map ≫ eHomWhiskerRight (C := C) SSet (f : X ⟶ Y) X)
    (V X X (𝟙 (of X))) (V X X (f ≫ g)))

/-- Two tetrahedra and a prism relative to the entire 023 spine. -/
structure Recovery where
  left : Δ[3] ⊗ T ⟶ sHom X X
  right : Δ[3] ⊗ T ⟶ sHom X X
  left₀ : stdSimplex.δ 0 ▷ T ≫ left = m.triangle ≫ F
  left₂ : stdSimplex.δ 2 ▷ T ≫ left = n.triangle
  left₃ : stdSimplex.δ 3 ▷ T ≫ left = square f g η h 1 0
  right₀ : stdSimplex.δ 0 ▷ T ≫ right = fst _ _ ≫ SSet.yonedaEquiv.symm β.simplex ≫ B
  right₂ : stdSimplex.δ 2 ▷ T ≫ right = stdSimplex.σ 1 ▷ T ≫ run h
  right₃ : stdSimplex.δ 3 ▷ T ≫ right = square f g η h 0 1
  trace : Comparison (stdSimplex.δ 1 ▷ T ≫ left) (stdSimplex.δ 1 ▷ T ≫ right) n.map h

private theorem whiskered :
    stdSimplex.δ 2 ▷ T ≫ fst _ _ ≫ SSet.yonedaEquiv.symm β.simplex ≫ B = fixed T η ≫ A ≫ B ∧
    stdSimplex.δ 0 ▷ T ≫ fst _ _ ≫ SSet.yonedaEquiv.symm β.simplex ≫ B = q ≫ F ∧
    stdSimplex.δ 1 ▷ T ≫ fst _ _ ≫ SSet.yonedaEquiv.symm β.simplex ≫ B =
      SSet.const (V X X (f ≫ g)) := by
  have e : fixed T (leftFirst f g η) = fixed T η ≫ A := by
    rw [fixed, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun t ↦ fst _ _ ≫ SSet.yonedaEquiv.symm t) (post_edge η f).symm
  have d : fixed T (leftSecond f g ε) =
      fixed T ε ≫ eHomWhiskerRight (C := C) SSet (f : X ⟶ Y) Y := by
    rw [fixed, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp]
    exact congrArg (fun t ↦ fst _ _ ≫ SSet.yonedaEquiv.symm t) (pre_edge f ε).symm
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, ← Category.assoc _ _ B,
      stdSimplex.δ_comp_yonedaEquiv_symm]
  · rw [β.d₂, ← Category.assoc, ← Category.assoc _ A, ← e]
  · rw [β.d₀, ← Category.assoc, ← postCounit, Category.assoc (fixed T ε),
      eHom_whisker_exchange (C := C) SSet (f : X ⟶ Y) (g : Y ⟶ X),
      ← Category.assoc _ _ B, ← d]
    rfl
  · rw [β.d₁, ← Category.assoc]
    change fixed T (Edge.id (V X Y f)) ≫ B = _
    rw [fixed_id, SSet.const_comp]
    exact congrArg SSet.const (post_vertex f g)

theorem recover [Quasicategory (sHom X X)] :
    Nonempty (Recovery f g η ε β h m n) := by
  obtain ⟨s, t, u, v, w⟩ := sides f g η h
  obtain ⟨x, y, z⟩ := whiskered (T := T) f g η ε β
  have k := (cylinderMappingFiberHomEquiv _ _ h).property
  obtain ⟨D, d₀, d₂, d₃⟩ := extend (m.triangle ≫ F) n.triangle (square f g η h 1 0)
    (by rw [← Category.assoc, m.first, t, Category.assoc])
    (by rw [← Category.assoc, m.diagonal, n.second]) (n.first.trans s.symm)
  obtain ⟨E, e₀, e₂, e₃⟩ := extend (fst _ _ ≫ SSet.yonedaEquiv.symm β.simplex ≫ B)
    (stdSimplex.σ 1 ▷ T ≫ run h) (square f g η h 0 1) (x.trans v.symm)
    (by rw [z, repeat_tgt _ k.2]) (by rw [u, repeat₂])
  obtain ⟨i, j, l⟩ := missing D
  obtain ⟨a, b, c⟩ := missing E
  refine ⟨⟨D, E, d₀, d₂, d₃, e₀, e₂, e₃, Classical.choice
    (comparison _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_)⟩⟩
  · rw [i, a, d₃, e₃, w]
  · rw [j, b, e₀, d₀, y, ← Category.assoc, m.second]
  · rw [l, d₂, n.diagonal]
  · rw [c, e₂, repeat₁]
  · rw [a, e₃, square, CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁,
      CartesianMonoidalCategory.comp_lift_assoc, fixed_start, run, k.1, precomp (𝟙 (of X))]
    erw [eHomWhiskerRight_id, Category.comp_id]
  · rw [b, e₀, y, ← Category.assoc, fixed_end, SSet.const_comp]
    exact congrArg SSet.const (Varying.pre_vertex f g)

include β in
theorem homotopy [Quasicategory (sHom X X)] : Nonempty (SSet.Homotopy n.map h) := by
  obtain ⟨D⟩ := recover f g η ε β h m n
  exact ⟨D.trace.homotopy⟩

local notation "M" => unitMappingFiber f g

include β in
/-- Global families induce a retraction up to simplicial homotopy on all units. -/
theorem retraction [Quasicategory (sHom X X)]
    (a : Composite (run (𝟙 M) ≫ G) (fixed M (rightSecond f g ε)) (V Y X g) (V Y X g))
    (b : Composite (fixed (L g) η) (run (𝟙 (L g)) ≫ F)
      (V X X (𝟙 (of X))) (V X X (f ≫ g))) :
    Nonempty (SSet.Homotopy (a.map ≫ b.map) (𝟙 M)) := by
  refine homotopy f g η ε β (𝟙 M) a
    (n := ⟨a.map ≫ b.map, Δ[2] ◁ a.map ≫ b.triangle, ?_, ?_, ?_⟩)
  · rw [← whisker_exchange_assoc, b.first]
    exact CartesianMonoidalCategory.whiskerLeft_fst_assoc _ _ _
  · rw [← whisker_exchange_assoc, b.second, ← Category.assoc, ← run_naturality, Category.comp_id]
  · rw [← whisker_exchange_assoc, b.diagonal, run_naturality]

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose.UnitFamily
