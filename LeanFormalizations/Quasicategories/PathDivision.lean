module

public import LeanFormalizations.Quasicategories.PathsToFiber
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Forgetting the common endpoint in path coordinates

For a Kan fibration p : A → M with A Kan and a map q : B → M,
start with two paths ending over μ. Lift the second projected path
backwards through p from the endpoint of the first. Fill the outer
horn with these 02 and 12 edges. Its 01 edge represents division
in traversal order. The 12 edge and the second path give a forward
homotopy in the actual pullback. All choices extend relative to
monomorphisms of parameters.

[Fixed-face calculation](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1600#issuecomment-8084704352)
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.PathDivision

open PathsToFiber ContractibleLegPaths

noncomputable section

variable {A B M K L : SSet.{v}}

private theorem extend {U V : SSet.{v}} (i : U ⟶ V) (hi : anodyneExtensions i)
    (j : L ⟶ K) [Mono j] (p : A ⟶ M) [Fibration p]
    (a : U ⊗ K ⟶ A) (b : V ⊗ K ⟶ M) (d : V ⊗ L ⟶ A)
    (h : i ▷ L ≫ d = U ◁ j ≫ a) (ha : a ≫ p = i ▷ K ≫ b) (hd : d ≫ p = V ◁ j ≫ b) :
    ∃ r : V ⊗ K ⟶ A, i ▷ K ≫ r = a ∧ r ≫ p = b ∧ V ◁ j ≫ r = d := by
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  let f := P.isPushout.desc d a h
  have fl : P.inl ≫ f = d := P.isPushout.inl_desc _ _ _
  have fr : P.inr ≫ f = a := P.isPushout.inr_desc _ _ _
  have sq : CommSq f P.ι p b := ⟨by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, fl, ← Category.assoc P.inl, P.inl_ι]
      exact hd
    · rw [← Category.assoc, fr, ← Category.assoc P.inr, P.inr_ι]
      exact ha⟩
  obtain ⟨r⟩ := ((anodyneExtensions_pushoutObjObjι' P hi p (mem_fibrations p)).sq_hasLift
    sq).exists_lift
  refine ⟨r.l, ?_, r.fac_right, ?_⟩
  · rw [← show P.inr ≫ P.ι = i ▷ K from P.inr_ι, Category.assoc, r.fac_left, fr]
  · rw [← show P.inl ≫ P.ι = V ◁ j from P.inl_ι, Category.assoc, r.fac_left, fl]

local notation:max "d₁" i:max => stdSimplex.δ (i : Fin 2)
local notation:max "d₂" i:max => stdSimplex.δ (i : Fin 3)

/-- Prescribe the 02 edge and the projection of 12. Any triangle over
a subparameter with these data extends, including its whole 12 lift. -/
theorem extend_triangle (p : A ⟶ M) [Fibration p] [A.KanComplex]
    (a : Δ[1] ⊗ K ⟶ A) (b : Δ[1] ⊗ K ⟶ M)
    (hab : d₁ 0 ▷ K ≫ a ≫ p = d₁ 0 ▷ K ≫ b)
    (j : L ⟶ K) [Mono j] (d : Δ[2] ⊗ L ⟶ A)
    (h₀₂ : d₂ 1 ▷ L ≫ d = Δ[1] ◁ j ≫ a)
    (h₁₂ : d₂ 0 ▷ L ≫ d ≫ p = Δ[1] ◁ j ≫ b) :
    ∃ t : Δ[2] ⊗ K ⟶ A, d₂ 1 ▷ K ≫ t = a ∧
      d₂ 0 ▷ K ≫ t ≫ p = b ∧ Δ[2] ◁ j ≫ t = d := by
  have hδ : d₁ 0 ≫ d₂ 0 = d₁ 0 ≫ d₂ 1 := stdSimplex.δ_comp_δ_self (i := (0 : Fin 2))
  have h : d₁ 0 ▷ L ≫ d₂ 0 ▷ L ≫ d = Δ[0] ◁ j ≫ d₁ 0 ▷ K ≫ a := by
    rw [← Category.assoc, ← comp_whiskerRight, hδ, comp_whiskerRight,
      Category.assoc, h₀₂, whisker_exchange_assoc]
  obtain ⟨w, hw, hw', hwL⟩ := extend (d₁ 0)
    (rightAnodyneExtensions_le_anodyneExtensions _ rightAnodyneExtensions_terminalEndpoint)
    j p (d₁ 0 ▷ K ≫ a) b (d₂ 0 ▷ L ≫ d) h
    ((Category.assoc _ _ _).trans hab) ((Category.assoc _ _ _).trans h₁₂)
  let i := (horn 2 (2 : Fin 3)).ι
  let s := (tensorRight K).map_isPushout horn₂₂.isPushout
  let f := s.desc a w hw.symm
  have h02 : horn₂₂.ι₀₂ ▷ K ≫ f = a := s.inl_desc _ _ _
  have h12 : horn₂₂.ι₁₂ ▷ K ≫ f = w := s.inr_desc _ _ _
  have hf : i ▷ L ≫ d = _ ◁ j ≫ f := by
    apply ((tensorRight L).map_isPushout horn₂₂.isPushout).hom_ext
    · change horn₂₂.ι₀₂ ▷ L ≫ i ▷ L ≫ d = horn₂₂.ι₀₂ ▷ L ≫ _ ◁ j ≫ f
      rw [← Category.assoc, ← comp_whiskerRight, horn.ι_ι, ← whisker_exchange_assoc, h02]
      exact h₀₂
    · change horn₂₂.ι₁₂ ▷ L ≫ i ▷ L ≫ d = horn₂₂.ι₁₂ ▷ L ≫ _ ◁ j ≫ f
      rw [← Category.assoc, ← comp_whiskerRight, horn.ι_ι, ← whisker_exchange_assoc, h12]
      exact hwL.symm
  obtain ⟨t, ht, _, htL⟩ := extend i (anodyneExtensions.horn_ι 2) j (terminal.from A)
    f (terminal.from _) d hf (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  refine ⟨t, ?_, ?_, htL⟩
  · rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), comp_whiskerRight, Category.assoc, ht, h02]
  · rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), comp_whiskerRight, Category.assoc,
      ← Category.assoc (i ▷ K), ht, ← Category.assoc, h12, hw']

private theorem target (K : SSet.{v}) :
    d₁ 0 ▷ K = snd Δ[0] K ≫ leftCylinderEndpoint 1 K := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]

variable (p : A ⟶ M) (q : B ⟶ M) (μ : M _⦋0⦌) (x : A _⦋0⦌) (y : B _⦋0⦌)

/-- Uncurry a lift with prescribed final image. -/
abbrev run (a : K ⟶ obj p μ x) : Δ[1] ⊗ K ⟶ A :=
  (fixedSourceArrowsHomEquiv x (a ≫ path p μ x)).val

@[reassoc] theorem run_end (a : K ⟶ obj p μ x) :
    leftCylinderEndpoint 1 K ≫ run p μ x a = a ≫ PathsToFiber.eval p μ x ≫ incl p μ := by
  rw [eval_incl, run, fixedSourceArrowsHomEquiv_target, Category.assoc]

theorem run_start (a : K ⟶ obj p μ x) :
    leftCylinderEndpoint 0 K ≫ run p μ x a = SSet.const x :=
  (fixedSourceArrowsHomEquiv x (a ≫ path p μ x)).property

private theorem run_over (a : K ⟶ obj p μ x) :
    d₁ 0 ▷ K ≫ run p μ x a ≫ p = SSet.const μ := by
  rw [target, Category.assoc, run_end_assoc, incl, pullback.condition]
  simp [pt]

/-- A simultaneous choice on the whole parameter simplicial set.
The parameter need not be Kan or inhabited. -/
theorem triangle [Fibration p] [A.KanComplex] (a : K ⟶ obj p μ x) (b : K ⟶ obj q μ y) :
    ∃ t : Δ[2] ⊗ K ⟶ A, d₂ 1 ▷ K ≫ t = run p μ x a ∧
      d₂ 0 ▷ K ≫ t ≫ p = run q μ y b ≫ q := by
  have h (n : ℕ) : Limits.IsInitial ((Δ[n] : SSet.{v}) ⊗ ⊥_ _) :=
    Limits.IsInitial.isInitialObj (tensorLeft _) _ initialIsInitial
  obtain ⟨t, h₁, h₀, _⟩ := extend_triangle p (run p μ x a) (run q μ y b ≫ q)
    ((run_over _ _ _ _).trans (run_over _ _ _ _).symm) (initial.to K)
    ((h 2).to A) ((h 1).hom_ext _ _) ((h 1).hom_ext _ _)
  exact ⟨t, h₁, h₀⟩

/-- Compute the two legs of the mounted span from *any* such triangle.
The path in the pullback remembers both given endpoints. -/
theorem compare (a : K ⟶ obj p μ x) (b : K ⟶ obj q μ y) (t : Δ[2] ⊗ K ⟶ A)
    (h₀₂ : d₂ 1 ▷ K ≫ t = run p μ x a)
    (h₁₂ : d₂ 0 ▷ K ≫ t ≫ p = run q μ y b ≫ q) :
    ∃ (l : K ⟶ lifts p q x y) (H : Δ[1] ⊗ K ⟶ pullback p q),
      (fixedSourceArrowsHomEquiv x (l ≫ lifted p q x y)).val = d₂ 2 ▷ K ≫ t ∧
      leftCylinderEndpoint 0 K ≫ H = l ≫ toJoint p q x y ∧
      H ≫ pullback.fst p q = d₂ 0 ▷ K ≫ t ∧ H ≫ pullback.snd p q = run q μ y b ∧
      leftCylinderEndpoint 1 K ≫ H ≫ pullback.fst p q = a ≫ PathsToFiber.eval p μ x ≫ incl p μ ∧
      leftCylinderEndpoint 1 K ≫ H ≫ pullback.snd p q = b ≫ PathsToFiber.eval q μ y ≫ incl q μ ∧
      d₂ 2 ▷ K ≫ t ≫ p = (cylinderMappingFiberHomEquiv _ _ (l ≫ toPath p q x y)).val ∧
      d₂ 0 ▷ K ≫ t ≫ p = (cylinderMappingFiberHomEquiv _ _ (b ≫ project q μ y)).val ∧
      d₂ 1 ▷ K ≫ t ≫ p = (cylinderMappingFiberHomEquiv _ _ (a ≫ project p μ x)).val := by
  have h₀ : leftCylinderEndpoint 0 K ≫ d₂ 2 ▷ K = leftCylinderEndpoint 0 K ≫ d₂ 1 ▷ K := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rfl
  have h₁ : leftCylinderEndpoint 1 K ≫ d₂ 2 ▷ K = leftCylinderEndpoint 0 K ≫ d₂ 0 ▷ K := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rfl
  have h₂ : leftCylinderEndpoint 1 K ≫ d₂ 0 ▷ K = leftCylinderEndpoint 1 K ≫ d₂ 1 ▷ K := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
    rfl
  let e : K ⟶ fixedSourceArrows x := (fixedSourceArrowsHomEquiv x).symm
    ⟨d₂ 2 ▷ K ≫ t, by rw [← Category.assoc, h₀, Category.assoc, h₀₂, run_start]⟩
  have he : (fixedSourceArrowsHomEquiv x e).val = d₂ 2 ▷ K ≫ t := by
    simp only [e, Equiv.apply_symm_apply]
  have hv : e ≫ fixedSourceArrowsTarget x = leftCylinderEndpoint 0 K ≫ d₂ 0 ▷ K ≫ t := by
    rw [← fixedSourceArrowsHomEquiv_target, he, ← Category.assoc, h₁, Category.assoc]
  have ho : e ≫ fixedSourceArrowsTarget x ≫ p =
      stdSimplex.isTerminalObj₀.from K ≫ pt (q.app _ y) := by
    rw [← Category.assoc, hv, Category.assoc, Category.assoc, h₁₂, ← Category.assoc,
      run_start]
    simp [pt]
  let l : K ⟶ lifts p q x y := pullback.lift e _ ho
  have hl : l ≫ lifted p q x y = e := pullback.lift_fst _ _ _
  let H := pullback.lift (d₂ 0 ▷ K ≫ t) (run q μ y b) ((Category.assoc _ _ _).trans h₁₂)
  have hf : H ≫ pullback.fst p q = d₂ 0 ▷ K ≫ t := pullback.lift_fst _ _ _
  have hs : H ≫ pullback.snd p q = run q μ y b := pullback.lift_snd _ _ _
  refine ⟨l, H, by rw [hl, he], ?_, hf, hs, ?_, ?_, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hf, Category.assoc, toJoint_fst, ← Category.assoc l, hl, hv]
    · rw [Category.assoc, hs, run_start, Category.assoc, toJoint_snd, comp_const]
  · rw [hf, ← Category.assoc, h₂, Category.assoc, h₀₂, run_end]
  · rw [hs, run_end]
  · rw [toPath_val, hl, he, Category.assoc]
  · rw [project_val, h₁₂]
  · rw [project_val, ← Category.assoc, h₀₂]

end

end LeanFormalizations.Quasicategories.PathDivision
