module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# The actual internal-hom homotopy induced by a simplicial homotopy

Cisinski, Higher Categories and Homotopical Algebra, 3.1.20.
For arbitrary simplicial sets, a homotopy from f to g gives a homotopy
between the actual maps induced by precomposition. We use the right-hand
interval convention of Mathlib (equivalent to the printed left-hand one
via product symmetry), preserving the specified endpoints. We also give the
literal original left-interval construction and both endpoint readbacks.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The explicit permutation (k,(a,t)) ↦ ((k,t),a), with its chosen
Cartesian product projections in the category of simplicial sets. -/
noncomputable def precompositionIntervalShuffle (K A : SSet.{u}) :
    K ⊗ (A ⊗ Δ[1]) ⟶ (K ⊗ Δ[1]) ⊗ A :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _)) (snd _ _ ≫ fst _ _)

/-- At the actual zero endpoint of the displayed interval, the shuffle
inserts that same endpoint in the factor K. -/
theorem precompositionIntervalShuffle_zero (K A : SSet.{u}) :
    K ◁ (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ precompositionIntervalShuffle K A =
      (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) ▷ A := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [precompositionIntervalShuffle]
    · simp [precompositionIntervalShuffle]
  · simp [precompositionIntervalShuffle]

/-- The same formula for the actual one endpoint. -/
theorem precompositionIntervalShuffle_one (K A : SSet.{u}) :
    K ◁ (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ precompositionIntervalShuffle K A =
      (SSet.ι₁ : K ⟶ K ⊗ Δ[1]) ▷ A := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [precompositionIntervalShuffle]
    · simp [precompositionIntervalShuffle]
  · simp [precompositionIntervalShuffle]

/-- The cylinder induced by the actual supplied cylinder map H, not a
chosen unrelated homotopy. Its uncurried map evaluates a at H(k,t). -/
noncomputable def internalHomPrecompositionCylinder {K L : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ L) (X : SSet.{u}) :
    (ihom L).obj X ⊗ Δ[1] ⟶ (ihom K).obj X :=
  MonoidalClosed.curry (precompositionIntervalShuffle K ((ihom L).obj X) ≫
    H ▷ ((ihom L).obj X) ≫ (ihom.ev L).app X)

/-- Read back the actual uncurried map of the induced cylinder. -/
theorem internalHomPrecompositionCylinder_uncurry {K L : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ L) (X : SSet.{u}) :
    MonoidalClosed.uncurry (internalHomPrecompositionCylinder H X) =
      precompositionIntervalShuffle K ((ihom L).obj X) ≫
        H ▷ ((ihom L).obj X) ≫ (ihom.ev L).app X :=
  MonoidalClosed.uncurry_curry _

/-- The first endpoint is precomposition by exactly the first supplied
map of the original cylinder. -/
theorem internalHomPrecompositionCylinder_zero {K L : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ L) (f : K ⟶ L) (h : SSet.ι₀ ≫ H = f) (X : SSet.{u}) :
    SSet.ι₀ ≫ internalHomPrecompositionCylinder H X = (MonoidalClosed.pre f).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, internalHomPrecompositionCylinder_uncurry,
    MonoidalClosed.uncurry_pre]
  rw [← Category.assoc, precompositionIntervalShuffle_zero, ← comp_whiskerRight_assoc, h]

/-- The second endpoint is precomposition by exactly the second supplied
map of the original cylinder. -/
theorem internalHomPrecompositionCylinder_one {K L : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ L) (g : K ⟶ L) (h : SSet.ι₁ ≫ H = g) (X : SSet.{u}) :
    SSet.ι₁ ≫ internalHomPrecompositionCylinder H X = (MonoidalClosed.pre g).app X := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, internalHomPrecompositionCylinder_uncurry,
    MonoidalClosed.uncurry_pre]
  rw [← Category.assoc, precompositionIntervalShuffle_one, ← comp_whiskerRight_assoc, h]

/-- Cisinski 3.1.20 in the original arbitrary raw simplicial setting:
a cylinder with both specified endpoints, inducing a cylinder between
the actual maps on internal homs. -/
theorem internalHomPrecomposition_homotopy {K L : SSet.{u}} {f g : K ⟶ L}
    (H : SSet.Homotopy f g) (X : SSet.{u}) :
    ∃ T : (ihom L).obj X ⊗ Δ[1] ⟶ (ihom K).obj X,
      SSet.ι₀ ≫ T = (MonoidalClosed.pre f).app X ∧
      SSet.ι₁ ≫ T = (MonoidalClosed.pre g).app X :=
  ⟨internalHomPrecompositionCylinder H.h X,
    internalHomPrecompositionCylinder_zero H.h f H.h₀ X,
    internalHomPrecompositionCylinder_one H.h g H.h₁ X⟩


/-- Actual Cartesian switch of the two chosen factors (used in both
directions, with no replacement of the interval or endpoints). -/
noncomputable def precompositionCartesianSwap (A B : SSet.{u}) :
    A ⊗ B ⟶ B ⊗ A :=
  lift (snd _ _) (fst _ _)

/-- The original left-hand cylinder endpoint in the author's convention. -/
noncomputable def precompositionLeftEndpoint (K : SSet.{u}) (e : Fin 2) :
    K ⟶ Δ[1] ⊗ K :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm e)) (𝟙 K)

/-- The actual right zero endpoint switches to the original left zero. -/
theorem precompositionRightZero_to_left (K : SSet.{u}) :
    SSet.ι₀ ≫ precompositionCartesianSwap K Δ[1] =
      precompositionLeftEndpoint K 0 := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [precompositionCartesianSwap,
    precompositionLeftEndpoint]

/-- The actual right one endpoint switches to the original left one. -/
theorem precompositionRightOne_to_left (K : SSet.{u}) :
    SSet.ι₁ ≫ precompositionCartesianSwap K Δ[1] =
      precompositionLeftEndpoint K 1 := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [precompositionCartesianSwap,
    precompositionLeftEndpoint]

/-- The original left zero endpoint switches back to the actual right zero. -/
theorem precompositionLeftZero_to_right (K : SSet.{u}) :
    precompositionLeftEndpoint K 0 ≫ precompositionCartesianSwap Δ[1] K = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [precompositionCartesianSwap,
    precompositionLeftEndpoint]

/-- The original left one endpoint switches back to the actual right one. -/
theorem precompositionLeftOne_to_right (K : SSet.{u}) :
    precompositionLeftEndpoint K 1 ≫ precompositionCartesianSwap Δ[1] K = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [precompositionCartesianSwap,
    precompositionLeftEndpoint]

/-- The exact original supplied left cylinder H induces the original
left cylinder on internal homs. The two actual factor switches are exposed. -/
noncomputable def leftInternalHomPrecompositionCylinder {K L : SSet.{u}}
    (H : Δ[1] ⊗ K ⟶ L) (X : SSet.{u}) :
    Δ[1] ⊗ (ihom L).obj X ⟶ (ihom K).obj X :=
  precompositionCartesianSwap Δ[1] ((ihom L).obj X) ≫
    internalHomPrecompositionCylinder (precompositionCartesianSwap K Δ[1] ≫ H) X

/-- The original left zero endpoint restricts to precomposition by the
actual supplied f, with its supplied endpoint equation. -/
theorem leftInternalHomPrecompositionCylinder_zero {K L : SSet.{u}}
    (H : Δ[1] ⊗ K ⟶ L) (f : K ⟶ L)
    (h : precompositionLeftEndpoint K 0 ≫ H = f) (X : SSet.{u}) :
    precompositionLeftEndpoint ((ihom L).obj X) 0 ≫
      leftInternalHomPrecompositionCylinder H X = (MonoidalClosed.pre f).app X := by
  have h' : SSet.ι₀ ≫ (precompositionCartesianSwap K Δ[1] ≫ H) = f := by
    rw [← Category.assoc, precompositionRightZero_to_left, h]
  rw [leftInternalHomPrecompositionCylinder, ← Category.assoc,
    precompositionLeftZero_to_right]
  exact internalHomPrecompositionCylinder_zero _ f h' X

/-- The original left one endpoint restricts to precomposition by the
actual supplied g, with its supplied endpoint equation. -/
theorem leftInternalHomPrecompositionCylinder_one {K L : SSet.{u}}
    (H : Δ[1] ⊗ K ⟶ L) (g : K ⟶ L)
    (h : precompositionLeftEndpoint K 1 ≫ H = g) (X : SSet.{u}) :
    precompositionLeftEndpoint ((ihom L).obj X) 1 ≫
      leftInternalHomPrecompositionCylinder H X = (MonoidalClosed.pre g).app X := by
  have h' : SSet.ι₁ ≫ (precompositionCartesianSwap K Δ[1] ≫ H) = g := by
    rw [← Category.assoc, precompositionRightOne_to_left, h]
  rw [leftInternalHomPrecompositionCylinder, ← Category.assoc,
    precompositionLeftOne_to_right]
  exact internalHomPrecompositionCylinder_one _ g h' X

/-- Cisinski 3.1.20 with the literal original left-hand interval,
arbitrary raw simplicial sets, and both supplied endpoint equations. -/
theorem leftInternalHomPrecomposition_homotopy {K L : SSet.{u}} {f g : K ⟶ L}
    (H : Δ[1] ⊗ K ⟶ L)
    (h₀ : precompositionLeftEndpoint K 0 ≫ H = f)
    (h₁ : precompositionLeftEndpoint K 1 ≫ H = g) (X : SSet.{u}) :
    ∃ T : Δ[1] ⊗ (ihom L).obj X ⟶ (ihom K).obj X,
      precompositionLeftEndpoint ((ihom L).obj X) 0 ≫ T = (MonoidalClosed.pre f).app X ∧
      precompositionLeftEndpoint ((ihom L).obj X) 1 ≫ T = (MonoidalClosed.pre g).app X :=
  ⟨leftInternalHomPrecompositionCylinder H X,
    leftInternalHomPrecompositionCylinder_zero H f h₀ X,
    leftInternalHomPrecompositionCylinder_one H g h₁ X⟩

end LeanFormalizations.Quasicategories
