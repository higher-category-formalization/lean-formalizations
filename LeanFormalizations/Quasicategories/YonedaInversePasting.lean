module

public import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
public import LeanFormalizations.Quasicategories.PointYonedaNaturality
public import LeanFormalizations.Quasicategories.SectionSpaceFunctorOver
public import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.HornBoundaryPushout
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Pasting comparisons for the inverse Yoneda construction

The three comparisons are inputs, including the one for the composite.
The triangle in the strict section space keeps evaluation at the identity
fixed over the entire parameter space. Compare the
[existing client, `yon-inverse-pasting`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/706#issuecomment-7979942073)
of [§9](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/09-yoneda.rzk.md#L329-L402).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.YonedaInversePasting

noncomputable section

variable {A X Y : SSet.{u}}

private theorem faces {f g : (∂Δ[1] : SSet.{u}) ⊗ A ⟶ X}
    (h : ∀ i : Fin 2, boundary.ι i ▷ A ≫ f = boundary.ι i ▷ A ≫ g) : f = g := by
  apply (cancel_epi (β_ A _).hom).mp
  apply curry_injective
  apply boundary.hom_ext
  intro i
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_curry,
    BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_right_assoc,
    h i]

private abbrev d (i : Fin 2) (A : SSet.{u}) := stdSimplex.δ i ▷ A

-- The spine first gives the horn. Glue in the prescribed long edge over both
-- vertices before applying the lift, so none of the comparisons is reselected.
private theorem triangle (p : X ⟶ Y) (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p)
    (a b c : (Δ[1] : SSet.{u}) ⊗ A ⟶ X) (v : A ⟶ Y)
    (hab : d 0 A ≫ a = d 1 A ≫ b) (hac : d 1 A ≫ a = d 1 A ≫ c)
    (hbc : d 0 A ≫ b = d 0 A ≫ c)
    (ha : a ≫ p = snd _ A ≫ v) (hb : b ≫ p = snd _ A ≫ v) (hc : c ≫ p = snd _ A ≫ v) :
    ∃ t : (Δ[2] : SSet.{u}) ⊗ A ⟶ X,
      stdSimplex.δ (2 : Fin 3) ▷ A ≫ t = a ∧
      stdSimplex.δ (0 : Fin 3) ▷ A ≫ t = b ∧
      stdSimplex.δ (1 : Fin 3) ▷ A ≫ t = c ∧ t ≫ p = snd _ A ≫ v := by
  let H := (tensorRight A).map_isPushout horn₂₁.isPushout
  obtain ⟨m, hm, hn⟩ := H.exists_desc a b hab
  change horn₂₁.ι₀₁ ▷ A ≫ m = a at hm
  change horn₂₁.ι₁₂ ▷ A ≫ m = b at hn
  let i := (1 : Fin 3)
  let j := (horn 2 i).ι
  have compat : missingFaceBoundary i ▷ A ≫ m = (boundary 1).ι ▷ A ≫ c := by
    apply faces
    intro k
    rw [← Category.assoc, ← comp_whiskerRight, ← Category.assoc, ← comp_whiskerRight,
      boundary.ι_ι]
    fin_cases k
    · change (boundary.ι 0 ≫ missingFaceBoundary i) ▷ A ≫ m = d 0 A ≫ c
      have e : boundary.ι 0 ≫ missingFaceBoundary i =
          stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₁₂ := by
        rw [← cancel_mono j, Category.assoc, Category.assoc]
        rfl
      rw [e, comp_whiskerRight, Category.assoc, hn]
      exact hbc
    · change (boundary.ι 1 ≫ missingFaceBoundary i) ▷ A ≫ m = d 1 A ≫ c
      have e : boundary.ι 1 ≫ missingFaceBoundary i =
          stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₀₁ := by
        rw [← cancel_mono j, Category.assoc, Category.assoc]
        exact (stdSimplex.δ_comp_δ (show (1 : Fin 2) ≤ 1 by decide)).symm
      rw [e, comp_whiskerRight, Category.assoc, hm]
      exact hac
  let P := (tensorRight A).map_isPushout (hornBoundary_isPushout i)
  obtain ⟨z, hz, hc'⟩ := P.exists_desc m c compat
  change hornBoundaryInclusion i ▷ A ≫ z = m at hz
  change boundary.ι i ▷ A ≫ z = c at hc'
  let l := (boundary 2).ι ▷ A
  have : Mono l := (tensorRight A).map_mono _
  have sq : CommSq z l p (snd _ A ≫ v) := ⟨by
    rw [CartesianMonoidalCategory.whiskerRight_snd_assoc]
    apply P.hom_ext
    · change hornBoundaryInclusion i ▷ A ≫ z ≫ p =
          hornBoundaryInclusion i ▷ A ≫ snd _ A ≫ v
      rw [← Category.assoc, hz, CartesianMonoidalCategory.whiskerRight_snd_assoc]
      apply H.hom_ext
      · change horn₂₁.ι₀₁ ▷ A ≫ m ≫ p = horn₂₁.ι₀₁ ▷ A ≫ snd _ A ≫ v
        rw [← Category.assoc, hm, ha, CartesianMonoidalCategory.whiskerRight_snd_assoc]
      · change horn₂₁.ι₁₂ ▷ A ≫ m ≫ p = horn₂₁.ι₁₂ ▷ A ≫ snd _ A ≫ v
        rw [← Category.assoc, hn, hb, CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · change boundary.ι i ▷ A ≫ z ≫ p = boundary.ι i ▷ A ≫ snd _ A ≫ v
      rw [← Category.assoc, hc', hc, CartesianMonoidalCategory.whiskerRight_snd_assoc]⟩
  have := hp l (MorphismProperty.monomorphisms.infer_property l)
  have hu : j ▷ A ≫ sq.lift = m := by
    dsimp only [j]
    rw [← hornBoundaryInclusion_comp i, comp_whiskerRight, Category.assoc, sq.fac_left, hz]
  refine ⟨sq.lift, ?_, ?_, ?_, sq.fac_right⟩
  · rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), comp_whiskerRight, Category.assoc, hu]
    exact hm
  · rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), comp_whiskerRight, Category.assoc, hu]
    exact hn
  · change stdSimplex.δ i ▷ A ≫ sq.lift = c
    rw [← boundary.ι_ι, comp_whiskerRight, Category.assoc, sq.fac_left, hc']

variable {C D E B : SSet.{u}} (x : B _⦋0⦌) (p : C ⟶ B) (q : D ⟶ B) (r : E ⟶ B)

/-- The strict fiber carrying the coefficient at the representing vertex. -/
public abbrev inputs := pullback p (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B)

/-- Target projection from the point undercategory. -/
public abbrev arrows := joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ B)

/-- Sections indexed by the actual arrows out of x. -/
public abbrev sections := sectionSpace p (arrows x)

/-- The oriented edge of a specified coherent comparison. -/
@[expose] public def traceEdge (H : A ⊗ coherentIso.{u} ⟶ X) : (Δ[1] : SSet.{u}) ⊗ A ⟶ X :=
  lift (snd _ A) (fst _ A ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H

/-- A path from the chosen inverse at the image to the postcomposed inverse,
over the prescribed coefficient map throughout. -/
public structure Comparison (g : C ⟶ D) (hg : g ≫ q = p)
    (s : inputs x p ⟶ sections x p) (t : inputs x q ⟶ sections x q) where
  path : inputs x p ⊗ coherentIso.{u} ⟶ sections x q
  start : lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ path =
    vertexFiberMap p q g hg (SSet.const x) ≫ t
  finish : lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ path =
    s ≫ sectionSpacePostcompose p q g hg (arrows x)
  fixed : path ≫ pointUndercategorySectionEvaluation q x =
    fst _ coherentIso ≫ vertexFiberMap p q g hg (SSet.const x)

private theorem startEdge (H : A ⊗ coherentIso.{u} ⟶ X) :
    d 1 A ≫ traceEdge H = snd _ A ≫ lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H := by
  rw [traceEdge, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [d]
  · simp only [d, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero, comp_const]

private theorem finishEdge (H : A ⊗ coherentIso.{u} ⟶ X) :
    d 0 A ≫ traceEdge H = snd _ A ≫ lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H := by
  rw [traceEdge, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [d]
  · simp only [d, Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
      coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero, comp_const]

private theorem fixedEdge (H : A ⊗ coherentIso.{u} ⟶ X) (p : X ⟶ Y) (v : A ⟶ Y)
    (h : H ≫ p = fst _ coherentIso ≫ v) : traceEdge H ≫ p = snd _ A ≫ v := by
  rw [traceEdge, Category.assoc, h, CartesianMonoidalCategory.lift_fst_assoc]

variable (g : C ⟶ D) (h : D ⟶ E) (hg : g ≫ q = p) (hh : h ≫ r = q)
    (s : inputs x p ⟶ sections x p) (t : inputs x q ⟶ sections x q)
    (w : inputs x r ⟶ sections x r)

/-- For any independently specified comparisons, the comparison for the composite
is a composite of the comparison at the image and postcomposition of the first
comparison. The three paths and the filling are relative to identity evaluation.
Only the last evaluation needs a lifting property once the data are supplied. -/
public theorem pasting [B.Quasicategory] (hr : leftFibrations r)
    (G : Comparison x p q g hg s t) (H : Comparison x q r h hh t w)
    (K : Comparison x p r (g ≫ h) (by rw [Category.assoc, hh, hg]) s w) :
    ∃ T : (Δ[2] : SSet.{u}) ⊗ inputs x p ⟶ sections x r,
      stdSimplex.δ (2 : Fin 3) ▷ inputs x p ≫ T =
        Δ[1] ◁ vertexFiberMap p q g hg (SSet.const x) ≫ traceEdge H.path ∧
      stdSimplex.δ (0 : Fin 3) ▷ inputs x p ≫ T =
        traceEdge G.path ≫ sectionSpacePostcompose q r h hh (arrows x) ∧
      stdSimplex.δ (1 : Fin 3) ▷ inputs x p ≫ T = traceEdge K.path ∧
      T ≫ pointUndercategorySectionEvaluation r x =
        snd _ (inputs x p) ≫ vertexFiberMap p r (g ≫ h)
          (by rw [Category.assoc, hh, hg]) (SSet.const x) := by
  let u := vertexFiberMap p q g hg (SSet.const x)
  let v := vertexFiberMap q r h hh (SSet.const x)
  let n := sectionSpacePostcompose q r h hh (arrows x)
  let k := sectionSpacePostcompose p q g hg (arrows x)
  have hv := vertexFiberMap_comp p q r g h hg hh (SSet.const x)
  have hm := sectionSpacePostcompose_comp p q r g h hg hh
    (by rw [Category.assoc, hh, hg]) (arrows x)
  change u ≫ v = _ at hv
  change k ≫ n = _ at hm
  refine triangle _ (rlp_monomorphisms_pointUndercategorySectionEvaluation r hr x)
    (Δ[1] ◁ u ≫ traceEdge H.path) (traceEdge G.path ≫ n) (traceEdge K.path) _
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [d, ← whisker_exchange_assoc, finishEdge, H.finish,
      ← Category.assoc _ (traceEdge G.path), startEdge, G.start, Category.assoc, Category.assoc,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  · rw [d, ← whisker_exchange_assoc, startEdge, H.start,
      CartesianMonoidalCategory.whiskerLeft_snd_assoc, ← Category.assoc u, hv, startEdge, K.start]
  · rw [← Category.assoc, finishEdge, G.finish, finishEdge, K.finish,
      Category.assoc, Category.assoc, ← hm]
  · rw [Category.assoc, fixedEdge _ _ _ H.fixed, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
      hv]
  · rw [Category.assoc, sectionSpacePostcompose_pointUndercategorySectionEvaluation,
      ← Category.assoc, fixedEdge _ _ _ G.fixed, Category.assoc, hv]
  · exact fixedEdge _ _ _ K.fixed

end
end LeanFormalizations.Quasicategories.YonedaInversePasting
