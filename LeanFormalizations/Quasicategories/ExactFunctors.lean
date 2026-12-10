module

public import LeanFormalizations.Quasicategories.StableQuasicategories

/-!
# The square criteria for exact functors

For a map of stable quasicategories that preserves zero vertices, preservation
of pullback squares and preservation of pushout squares are equivalent. The
two preservation conditions evaluate the universal properties on the actual
image of each coherent square. See Lurie, *Higher Algebra*, Proposition
1.1.4.1, and Cnossen, *Stable Homotopy Theory and Higher Algebra*, Proposition
4.2.5.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {X Y : SSet.{u}}

/-- The map takes each zero vertex of the source to a zero vertex of the target. -/
def PreservesZeroVertices (f : X ⟶ Y) : Prop :=
  ∀ x : X _⦋0⦌, IsZero X x → IsZero Y (f.app (op ⦋0⦌) x)

/-- The image of each pullback square is a pullback square. -/
def PreservesPullbackSquares (f : X ⟶ Y) : Prop :=
  ∀ s : CoherentSquare X, IsPullbackSquare s → IsPullbackSquare (s ≫ f)

/-- The image of each pushout square is a pushout square. -/
def PreservesPushoutSquares (f : X ⟶ Y) : Prop :=
  ∀ s : CoherentSquare X, IsPushoutSquare s → IsPushoutSquare (s ≫ f)

/-- Exactness in square form, for maps between stable quasicategories. -/
def IsExactFunctor (f : X ⟶ Y) : Prop :=
  PreservesZeroVertices f ∧ PreservesPullbackSquares f ∧ PreservesPushoutSquares f

/-- Between stable quasicategories, preserving pullback squares and zero vertices suffices. -/
theorem isExactFunctor_iff_preservesPullbacks
    (hX : IsStableQuasicategory X) (hY : IsStableQuasicategory Y) (f : X ⟶ Y) :
    IsExactFunctor f ↔ PreservesZeroVertices f ∧ PreservesPullbackSquares f := by
  refine ⟨fun h => ⟨h.1, h.2.1⟩, ?_⟩
  rintro ⟨hZero, hPullback⟩
  refine ⟨hZero, hPullback, fun s hs => ?_⟩
  exact (hY.isPullbackSquare_iff_isPushoutSquare (s ≫ f)).mp
    (hPullback s ((hX.isPullbackSquare_iff_isPushoutSquare s).mpr hs))

/-- Between stable quasicategories, preserving pushout squares and zero vertices suffices. -/
theorem isExactFunctor_iff_preservesPushouts
    (hX : IsStableQuasicategory X) (hY : IsStableQuasicategory Y) (f : X ⟶ Y) :
    IsExactFunctor f ↔ PreservesZeroVertices f ∧ PreservesPushoutSquares f := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, ?_⟩
  rintro ⟨hZero, hPushout⟩
  refine ⟨hZero, fun s hs => ?_, hPushout⟩
  exact (hY.isPullbackSquare_iff_isPushoutSquare (s ≫ f)).mpr
    (hPushout s ((hX.isPullbackSquare_iff_isPushoutSquare s).mp hs))

end LeanFormalizations.Quasicategories
