module

public import LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.VaryingTriangleBoundary

/-!
# A section up to homotopy for transposition at a fixed counit

For the fixed-counit side of [A2 lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md),
vary the entire unit representative. On the endomorphism space of g
the right triangle of *Elements* Definition 2.1.1 suffices. Keep both
tetrahedra and compare their remaining faces relative to the spine.
-/

public section

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory (lift fst)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose.FixedCounit

open HomotopyTwoCategory Quasicategories

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

/-- All unit representatives, without imposing eligibility. -/
abbrev M := cylinderMappingFiber (V X X (𝟙 (of X))) (V X X (f ≫ g))

local notation "U" => L g
local notation "ℓ" => run (𝟙 U)
local notation "G" => eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X
local notation "F" => eHomWhiskerRight (C := C) SSet (f : X ⟶ Y) X

/-- Compose the varying unit whiskered by g with the fixed εg. -/
abbrev Forward :=
  Composite (run (𝟙 (M f g)) ≫ G) (fixed (M f g) (rightSecond f g ε))
    (V Y X g) (V Y X g)

/-- Compose the fixed η with the varying endomorphism whiskered by f. -/
abbrev Back :=
  Composite (fixed U η) (ℓ ≫ F) (V X X (𝟙 (of X))) (V X X (f ≫ g))

theorem choices [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)] :
    Nonempty (Forward f g ε × Back f g η) := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 (M f g))).property
  have k := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  obtain ⟨a⟩ : Nonempty (Forward f g ε) := by
    apply compose _ _ _ _ (fixed_end _ _)
    · rw [← Category.assoc, run, h.1, SSet.const_comp, Varying.pre_vertex g (𝟙 (of X))]
      exact congrArg SSet.const (congrArg (V Y X) (Category.comp_id g))
    · rw [fixed_start, ← Category.assoc, run, h.2, SSet.const_comp]
      exact congrArg SSet.const ((Varying.pre_vertex g (f ≫ g)).trans
        (congrArg (V Y X) (Category.assoc g f g).symm))
  obtain ⟨b⟩ : Nonempty (Back f g η) := by
    apply compose _ _ (fixed_start _ _)
    · rw [fixed_end, ← Category.assoc, run, k.1, SSet.const_comp, Varying.pre_vertex f g]
    · rw [← Category.assoc, run, k.2, SSet.const_comp, Varying.pre_vertex f g]
  exact ⟨a, b⟩

/-- The two triangles of the enriched square of ε and a variable θ : g ⇒ g. -/
def interchange (i j : Fin 2) : Δ[2] ⊗ U ⟶ sHom Y X :=
  lift (stdSimplex.σ i ▷ U ≫ fixed U ε) (stdSimplex.σ j ▷ U ≫ ℓ) ≫ sHomComp Y Y X

private theorem sides :
    stdSimplex.δ 2 ▷ U ≫ interchange f g ε 0 1 = ℓ ≫ F ≫ G ∧
    stdSimplex.δ 0 ▷ U ≫ interchange f g ε 0 1 = fixed U (rightSecond f g ε) ∧
    stdSimplex.δ 2 ▷ U ≫ interchange f g ε 1 0 = fixed U (rightSecond f g ε) ∧
    stdSimplex.δ 0 ▷ U ≫ interchange f g ε 1 0 = ℓ ∧
    stdSimplex.δ 1 ▷ U ≫ interchange f g ε 0 1 =
      stdSimplex.δ 1 ▷ U ≫ interchange f g ε 1 0 := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [interchange, CartesianMonoidalCategory.comp_lift_assoc, repeat₂,
      repeat_src _ (fixed_start _ _)]
    refine (precomp (g ≫ f) ℓ).trans ?_
    exact congrArg (ℓ ≫ ·) (eHomWhiskerRight_comp (C := C) SSet (g : Y ⟶ X) (f : X ⟶ Y) X)
  · rw [interchange, CartesianMonoidalCategory.comp_lift_assoc, repeat₀, repeat_tgt _ h.2]
    exact (post _ g).trans (postCounit U)
  · rw [interchange, CartesianMonoidalCategory.comp_lift_assoc, repeat₂, repeat_src _ h.1]
    exact (post _ g).trans (postCounit U)
  · rw [interchange, CartesianMonoidalCategory.comp_lift_assoc, repeat₀,
      repeat_tgt _ (fixed_end _ _), precomp]
    erw [eHomWhiskerRight_id, Category.comp_id]
  · rw [interchange, interchange, CartesianMonoidalCategory.comp_lift_assoc,
      CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁, repeat₁, repeat₁]

variable (α : RightFiller f g η ε) (m : Forward f g ε) (n : Back f g η)

/-- Compare the two composites through the common diagonal of the square.
The second 012 face is precisely the original right triangle. -/
abbrev SectionPasting :=
  Pasting (interchange f g ε 0 1) (Δ[2] ◁ n.map ≫ m.triangle) (n.triangle ≫ G)
    (interchange f g ε 1 0) (stdSimplex.σ 0 ▷ U ≫ ℓ)
    (fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex) (n.map ≫ m.map) (𝟙 U)

theorem pasting [Quasicategory (sHom Y X)] :
    Nonempty (SectionPasting f g η ε α m n) := by
  obtain ⟨s, t, u, v, w⟩ := sides f g ε
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 U)).property
  apply paste
  · rw [← whisker_exchange_assoc, m.first, ← Category.assoc, ← run_naturality,
      Category.comp_id, ← Category.assoc, n.diagonal]
  · rw [← Category.assoc _ n.triangle, s, n.second, Category.assoc]
  · rw [t, ← whisker_exchange_assoc, m.second, fixed,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [repeat_src _ h.1, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, α.d₁]
    exact (fixed_id _ _).symm
  · rw [u, CartesianMonoidalCategory.whiskerRight_fst_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, α.d₀]
    rfl
  · rw [v, repeat₀]
  · rw [← Category.assoc, n.first, preUnit,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      α.d₂]
  · exact w
  · rw [← whisker_exchange_assoc, m.diagonal, run_naturality]
  · exact repeat₁ _ _
  · rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      α.d₂]
    exact fixed_start _ (rightFirst f g η)
  · rw [interchange, CartesianMonoidalCategory.comp_lift_assoc, repeat₁, repeat₁,
      CartesianMonoidalCategory.comp_lift_assoc, fixed_end, run, h.2]
    rw [precomp (𝟙 (of Y))]
    erw [eHomWhiskerRight_id, Category.comp_id]

include α in
/-- On the whole endomorphism space of g, the second transpose
provides a homotopy section of the first. -/
theorem section_homotopy [Quasicategory (sHom Y X)] :
    Nonempty (SSet.Homotopy (n.map ≫ m.map) (𝟙 U)) := by
  obtain ⟨D⟩ := pasting f g η ε α m n
  exact ⟨D.trace.homotopy⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose.FixedCounit
