module

public import LeanFormalizations.InfinityCosmos.IconCellRestriction
public import LeanFormalizations.InfinityCosmos.IconBatchRestriction
public import LeanFormalizations.InfinityCosmos.IconTransfiniteRestriction
public import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import all LeanFormalizations.InfinityCosmos.IconBatchRestriction
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# Fixed-label icon comparison for a relative cell complex

For the fixed-object part of Riehl–Verity, *Homotopy coherent adjunctions
and the formal theory of monads*, Lemma 4.4.2, use a supplied presentation by
walking hom attachments. Test only cell occurrences. Both diagrams in the
matching pullback can vary over the parameter simplicial set.
-/

public section

open HomotopicalAlgebra CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty SSet
open scoped Simplicial

universe u v w t

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace.Icon

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {A B C D : SCat.{u}} {f : A ⟶ B}
  {α : J → Type v} {K L : ∀ j, α j → SSet.{u}} {r : ∀ j a, K j a ⟶ L j a}
  (c : RelativeCellComplex.{t} (fun j a ↦ walkingSimplicialArrow.map (r j a)) f)
  (p : C ⟶ D)

/-- A lifting test on single homs suffices for an arbitrary well-ordered
presentation. Unused cell types impose no conditions. -/
theorem complex_rlp (W : MorphismProperty SSet.{u})
    (h : ∀ (a : RelativeCellComplex.Cells c) (x y : C),
      W.rlp (KanGeneratorSquare.comparison (r a.j a.i) (p.map x y))) (φ : B → C) :
    W.rlp (enrichedComparison f p φ) := by
  refine transfinite_rlp c.toTransfiniteCompositionOfShape p W ?_ φ
  intro j hj ψ
  let z := c.attachCells j hj
  exact W.rlp.of_isPullback (pushout z.isPushout.flip p ψ)
    (product_rlp z (ψ ∘ z.g₂.obj) p W fun a ↦ h ⟨j, hj, a⟩ _ _)

/-- Joyal fibration of the full comparison at each fixed object function.
Only the target homs between images have to be quasicategories explicitly. -/
theorem complex_categorical (hm : ∀ a : RelativeCellComplex.Cells c, Mono (r a.j a.i))
    (hq : ∀ x y : C, Quasicategory (p.obj x ⟶[SSet] p.obj y))
    (hp : ∀ x y : C, quasicategoryIsofibrations (p.map x y)) (φ : B → C) :
    categoricalFibrations (enrichedComparison f p φ) := by
  apply complex_rlp c p categoricalAnodyneExtensions
  intro a x y
  let := hm a
  let := hq x y
  exact local_comparison _ _ (hp x y)

/-- Local lifting against all monos gives the corresponding global strict
lifting property without assuming fibrancy of the homs. -/
theorem complex_trivial (hm : ∀ a : RelativeCellComplex.Cells c, Mono (r a.j a.i))
    (hp : ∀ x y : C, (monomorphisms SSet).rlp (p.map x y)) (φ : B → C) :
    (monomorphisms SSet).rlp (enrichedComparison f p φ) := by
  apply complex_rlp c p
  intro a x y
  let := hm a
  exact rlp_monomorphisms_leibnizCotensor (hp x y)
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (r a.j a.i) (p.map x y))

end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace.Icon
