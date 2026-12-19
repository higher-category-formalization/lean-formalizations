module

public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import Mathlib.CategoryTheory.Comma.Over.Basic
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct

/-!
# Correcting a lift over its prescribed base

The final lifting steps in the proofs of HTT
[2.2.3.12](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L715-L734)
and [2.2.3.14](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L772-L789)
start with an extension whose restriction is only homotopic to the specified boundary.
For a right fibration, fix the terminal value of the extension and lift the entire
homotopy, relative to the prescribed subcylinder. Its initial value is a strict extension.
The general cylinder lemma allows the projection of the homotopy to vary; only the
slice corollaries take this projection to be constant in the time coordinate.

The terminal prism used inside `CofinalRestriction.rightAnodyneExtensions_of_deformation`
has the same pushout-product. Here we retain the filler and both boundary equations.
-/

public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem whisker_terminal_vertex (A : SSet.{u}) :
    A ◁ stdSimplex.δ (0 : Fin 2) = fst A Δ[0] ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- Lift a base cylinder through a right fibration, extending the specified lift on the
subcylinder and retaining the prescribed map on the whole terminal end. -/
theorem exists_relativeCylinderLift_of_rightFibrations {A B X S : SSet.{u}}
    (i : A ⟶ B) [Mono i] (p : X ⟶ S) (hp : rightFibrations p)
    (side : A ⊗ Δ[1] ⟶ X) (top : B ⟶ X) (base : B ⊗ Δ[1] ⟶ S)
    (glue : SSet.ι₁ ≫ side = i ≫ top)
    (side_over : side ≫ p = i ▷ Δ[1] ≫ base) (top_over : top ≫ p = SSet.ι₁ ≫ base) :
    ∃ K : B ⊗ Δ[1] ⟶ X, i ▷ Δ[1] ≫ K = side ∧ SSet.ι₁ ≫ K = top ∧ K ≫ p = base := by
  let j := stdSimplex.δ.{u} (0 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have w : (i ▷ Δ[0]) ≫ fst B Δ[0] ≫ top = (A ◁ j) ≫ side := by
    rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, whisker_terminal_vertex, Category.assoc, glue]
  let d := P.isPushout.desc (fst B Δ[0] ≫ top) side w
  have dl : P.inl ≫ d = fst B Δ[0] ≫ top := P.isPushout.inl_desc _ _ _
  have dr : P.inr ≫ d = side := P.isPushout.inr_desc _ _ _
  have sq : CommSq d P.ι p base := ⟨by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, dl, ← Category.assoc P.inl, P.inl_ι]
      change (fst B Δ[0] ≫ top) ≫ p = (B ◁ j) ≫ base
      rw [whisker_terminal_vertex, Category.assoc, top_over, Category.assoc]
    · rw [← Category.assoc, dr, ← Category.assoc P.inr, P.inr_ι]
      exact side_over⟩
  obtain ⟨k⟩ := ((rightAnodyneExtensions_cartesianPushoutProduct
    rightAnodyneExtensions_terminalEndpoint P p hp).sq_hasLift sq).exists_lift
  have side_eq : i ▷ Δ[1] ≫ k.l = side := by
    rw [← show P.inr ≫ P.ι = i ▷ Δ[1] from P.inr_ι, Category.assoc, k.fac_left, dr]
  have end_eq : (B ◁ j) ≫ k.l = fst B Δ[0] ≫ top := by
    rw [← show P.inl ≫ P.ι = B ◁ j from P.inl_ι, Category.assoc, k.fac_left, dl]
  let atPoint := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B)
  have retract : atPoint ≫ fst B Δ[0] = 𝟙 B := CartesianMonoidalCategory.lift_fst _ _
  refine ⟨k.l, side_eq, ?_, k.fac_right⟩
  rw [whisker_terminal_vertex, Category.assoc] at end_eq
  simpa only [← Category.assoc atPoint, retract, Category.id_comp] using congrArg (atPoint ≫ ·) end_eq

/-- Correct a proposed extension in the slice. The terminal map `e ≫ g` need not have
boundary `a`: on the boundary it agrees with `a ≫ f ≫ g`. The homotopy from the
identity to `f ≫ g` is over `S`. The corrected extension is the initial end of a
homotopy with exactly the given restriction on `A` and projection on `B`. -/
theorem exists_rectifiedExtension_over {S : SSet.{u}} {A B X Y : Over S}
    (i : A ⟶ B) [Mono i.left] (hp : rightFibrations X.hom) (f : X ⟶ Y) (g : Y ⟶ X)
    (H : X.left ⊗ Δ[1] ⟶ X.left) (h₀ : SSet.ι₀ ≫ H = 𝟙 _)
    (h₁ : SSet.ι₁ ≫ H = f.left ≫ g.left) (hS : H ≫ X.hom = fst _ _ ≫ X.hom)
    (a : A ⟶ X) (e : B ⟶ Y) (he : i ≫ e = a ≫ f) :
    ∃ (l : B ⟶ X) (K : B.left ⊗ Δ[1] ⟶ X.left), i ≫ l = a ∧
      SSet.ι₀ ≫ K = l.left ∧ SSet.ι₁ ≫ K = e.left ≫ g.left ∧
      i.left ▷ Δ[1] ≫ K = a.left ▷ Δ[1] ≫ H ∧ K ≫ X.hom = fst _ _ ≫ B.hom := by
  have tri : i.left ≫ e.left = a.left ≫ f.left := congrArg Over.Hom.left he
  obtain ⟨K, hside, hend, hbase⟩ := exists_relativeCylinderLift_of_rightFibrations i.left X.hom hp
    (a.left ▷ Δ[1] ≫ H) (e.left ≫ g.left) (fst _ _ ≫ B.hom) (by
      rw [SSet.ι₁_comp_assoc, h₁, ← Category.assoc i.left, tri, Category.assoc]) (by
      rw [Category.assoc, hS, CartesianMonoidalCategory.whiskerRight_fst_assoc, Over.w,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Over.w]) (by
      rw [Category.assoc, Over.w, Over.w, SSet.ι₁_fst_assoc])
  let l : B ⟶ X := Over.homMk (SSet.ι₀ ≫ K) (by rw [Category.assoc, hbase, SSet.ι₀_fst_assoc])
  refine ⟨l, K, ?_, rfl, hend, hside, hbase⟩
  apply Over.OverMorphism.ext
  change i.left ≫ SSet.ι₀ ≫ K = a.left
  rw [← SSet.ι₀_comp_assoc, hside, SSet.ι₀_comp_assoc, h₀, Category.comp_id]

/-- For this fixed slice monomorphism, surjectivity of restriction of ordinary
triangles transfers to the homotopy-dominated right fibration. -/
theorem surjective_restriction_of_homotopyDomination {S : SSet.{u}} {A B X Y : Over S}
    (i : A ⟶ B) [Mono i.left] (hp : rightFibrations X.hom) (f : X ⟶ Y) (g : Y ⟶ X)
    (H : X.left ⊗ Δ[1] ⟶ X.left) (h₀ : SSet.ι₀ ≫ H = 𝟙 _)
    (h₁ : SSet.ι₁ ≫ H = f.left ≫ g.left) (hS : H ≫ X.hom = fst _ _ ≫ X.hom)
    (extend : Function.Surjective (fun e : B ⟶ Y ↦ i ≫ e)) :
    Function.Surjective (fun l : B ⟶ X ↦ i ≫ l) := by
  intro a
  obtain ⟨e, he⟩ := extend (a ≫ f)
  obtain ⟨l, _, hl, _⟩ := exists_rectifiedExtension_over i hp f g H h₀ h₁ hS a e he
  exact ⟨l, hl⟩

end LeanFormalizations.Quasicategories
