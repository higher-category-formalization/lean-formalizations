module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Relative comparison for one flexible-weight cell

The comparison between two specified one-cell attachments is a pullback of the
ambient Leibniz cotensor map when the displayed projection equations hold.
This is a step toward Riehl–Verity, *Elements of ∞-Category Theory*, 6.2.8(iii),
printed p. 190: <https://elements-book.github.io/elements.pdf#page=204>.
-/

public section

open CategoryTheory Limits

universe v u

namespace LeanFormalizations.InfinityCosmos

variable {C : Type u} [Category.{v} C]

/-- For two specified stage pullbacks, the actual relative matching map is the
base change of the actual map into the Leibniz pullback. -/
theorem isPullback_relativeCellMatching
    {F₀ G₀ FBoundary GBoundary FCell GCell F₁ G₁ M L : C}
    {bF : F₀ ⟶ FBoundary} {bG : G₀ ⟶ GBoundary}
    {rF : FCell ⟶ FBoundary} {rG : GCell ⟶ GBoundary}
    {c₀ : F₀ ⟶ G₀} {cBoundary : FBoundary ⟶ GBoundary} {cCell : FCell ⟶ GCell}
    {f₀ : F₁ ⟶ F₀} {fCell : F₁ ⟶ FCell}
    {g₀ : G₁ ⟶ G₀} {gCell : G₁ ⟶ GCell}
    {m₀ : M ⟶ F₀} {m₁ : M ⟶ G₁}
    {lBoundary : L ⟶ FBoundary} {lCell : L ⟶ GCell}
    {step : F₁ ⟶ M} {base : M ⟶ L} {leibniz : FCell ⟶ L}
    (hF : IsPullback f₀ fCell bF rF) (hG : IsPullback g₀ gCell bG rG)
    (hM : IsPullback m₀ m₁ c₀ g₀) (hL : IsPullback lBoundary lCell cBoundary rG)
    (hb : bF ≫ cBoundary = c₀ ≫ bG)
    (hstep₀ : step ≫ m₀ = f₀)
    (hstepCell : step ≫ (m₁ ≫ gCell) = fCell ≫ cCell)
    (hbaseBoundary : base ≫ lBoundary = m₀ ≫ bF)
    (hbaseCell : base ≫ lCell = m₁ ≫ gCell)
    (hleibnizBoundary : leibniz ≫ lBoundary = rF)
    (hleibnizCell : leibniz ≫ lCell = cCell) :
    IsPullback step fCell base leibniz := by
  have hOuter : IsPullback (base ≫ lCell) m₀ rG (bF ≫ cBoundary) := by
    rw [hbaseCell, hb]
    exact hM.flip.paste_horiz hG.flip
  have hMid : IsPullback base m₀ lBoundary bF :=
    hOuter.of_right hbaseBoundary hL.flip
  have hLarge : IsPullback (step ≫ m₀) fCell bF (leibniz ≫ lBoundary) := by
    rw [hstep₀, hleibnizBoundary]
    exact hF
  apply hLarge.of_right _ hMid.flip
  apply hL.hom_ext
  · calc
      (step ≫ base) ≫ lBoundary = step ≫ (m₀ ≫ bF) := by
        rw [Category.assoc, hbaseBoundary]
      _ = f₀ ≫ bF := by rw [← Category.assoc, hstep₀]
      _ = fCell ≫ rF := hF.w
      _ = (fCell ≫ leibniz) ≫ lBoundary := by
        rw [Category.assoc, hleibnizBoundary]
  · calc
      (step ≫ base) ≫ lCell = step ≫ (m₁ ≫ gCell) := by
        rw [Category.assoc, hbaseCell]
      _ = fCell ≫ cCell := hstepCell
      _ = (fCell ≫ leibniz) ≫ lCell := by
        rw [Category.assoc, hleibnizCell]

end LeanFormalizations.InfinityCosmos
