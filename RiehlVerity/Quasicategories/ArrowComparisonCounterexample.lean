module

public import RiehlVerity.Quasicategories.ArrowComparisonShapes
import LeanFormalizations.Quasicategories.TrianglePrismGluing
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.Tactic.FinCases

/-!
# Both failures of the arrow comparison (Elements 3.1.1 and Exercise 3.1.i)

We use the same explicit quasicategory for both failures. The free tags give
distinct representatives of the identity. For nonfaithfulness the square carries
the product of the increments in its two coordinates, taken on consecutive edges.
Its horizontal restrictions coincide and its vertical restrictions are constant.
A triangle witnessing idempotence would give a prism with three copies of this
square as sides. The cocycle forces the flux of that square to vanish.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.ArrowComparisonCounterexample

noncomputable section

open ArrowHomotopyComparison SimplicialSquareGluing
open SSet.HomotopyCategory (homMk)

private def tagged {n : ℕ} (t : Fin (n + 1) → Fin (n + 1) → Bool)
    (h : ∀ i, t i i = false) : Data (Fin (n + 1)) :=
  ⟨OrderHom.const _ 0, t, h, fun _ _ _ ↦ 0, by intros; rfl, by intros; rfl,
    by intros; rfl, by intros; rfl⟩

private def vertex : Q _⦋0⦌ := tagged (fun _ _ ↦ false) (fun _ ↦ rfl)

private def loop : Q.Edge vertex vertex :=
  Edge.mk (tagged (fun i j ↦ decide (i < j)) (by simp))
    (by apply Data.ext <;> first | rfl | (funext i j; fin_cases i; fin_cases j; rfl))
    (by apply Data.ext <;> first | rfl | (funext i j; fin_cases i; fin_cases j; rfl))

private def contraction : Edge.CompStruct loop (.id vertex) (.id vertex) :=
  ⟨tagged (fun i j ↦ decide (i = 0 ∧ j = 1)) (by intro i; fin_cases i <;> rfl),
    by apply Data.ext <;> first | rfl | (funext i j; fin_cases i <;> fin_cases j <;> rfl),
    by rfl,
    by apply Data.ext <;> first | rfl | (funext i j; fin_cases i <;> fin_cases j <;> rfl)⟩


private abbrev arrows := (ihom (Δ[1] : SSet.{0})).obj Q

private def name (e : Q.Edge vertex vertex) : arrows _⦋0⦌ :=
  SSet.unitHomEquiv _ (curry' (SSet.yonedaEquiv.symm e.edge))

private lemma eval_name (e : Q.Edge vertex vertex) :
    (evaluatedEdge (name e)).edge = e.edge := by
  rw [evaluatedEdge_edge_uncurry, name, Equiv.symm_apply_apply, uncurry'_curry',
    Equiv.apply_symm_apply]

private lemma image_name (e : Q.Edge vertex vertex) :
    (comparison Q).obj (.mk (name e)) = Arrow.mk (homMk e) := by
  rw [comparison_obj_mk]
  suffices ∀ {a b : Q _⦋0⦌} (f : Q.Edge a b), f.edge = e.edge →
      Arrow.mk (homMk f) = Arrow.mk (homMk e) from this _ (eval_name e)
  intro a b f h
  have ha := f.src_eq.symm.trans ((congrArg (Q.δ 1) h).trans e.src_eq)
  have hb := f.tgt_eq.symm.trans ((congrArg (Q.δ 0) h).trans e.tgt_eq)
  subst a b
  rw [Edge.ext h]

/-- Two different interval diagrams become the same arrow in the homotopy category. -/
theorem not_injective : ¬ Function.Injective (comparison Q).obj := by
  intro h
  have eq := HomotopyCategory.homMk_comp_homMk contraction
  rw [HomotopyCategory.homMk_id, Category.comp_id] at eq
  have same : name loop = name (.id vertex) := by
    have hx : (comparison Q).obj (.mk (name loop)) =
        (comparison Q).obj (.mk (name (.id vertex))) := by
      rw [image_name, image_name, eq, HomotopyCategory.homMk_id]
    exact congrArg HomotopyCategory.objEquiv (h hx)
  have e := eval_name loop
  rw [same, eval_name] at e
  exact Bool.false_ne_true (congrArg (fun z : Data (Fin 2) ↦ z.tag 0 1) e)

private def label (f : (Δ[2] : SSet.{0}) ⟶ Q) : ℤ :=
  (show Data (Fin 3) from SSet.yonedaEquiv f).area 0 1 2

private lemma tetra (f : (Δ[3] : SSet.{0}) ⟶ Q) :
    label (stdSimplex.δ 0 ≫ f) - label (stdSimplex.δ 1 ≫ f) +
    label (stdSimplex.δ 2 ≫ f) - label (stdSimplex.δ 3 ≫ f) = 0 := by
  simp only [label, stdSimplex.yonedaEquiv_δ_comp]
  let z : Data (Fin 4) := SSet.yonedaEquiv f
  change z.area 1 2 3 - z.area 0 2 3 + z.area 0 1 3 - z.area 0 1 2 = 0
  have := z.cocycle 0 1 2 3
  omega

open TrianglePrism

private def flux (g : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Q) :=
  label (triangle01 ≫ g) - label (triangle10 ≫ g)

/-- The alternating sum over the three tetrahedra cancels the two internal faces. -/
private lemma prism_flux (f : prism.{0} ⟶ Q) :
    flux (stdSimplex.δ 0 ▷ Δ[1] ≫ f) - flux (stdSimplex.δ 1 ▷ Δ[1] ≫ f) +
    flux (stdSimplex.δ 2 ▷ Δ[1] ≫ f) = label (ι₁ ≫ f) - label (ι₀ ≫ f) := by
  have a := tetra (cell 0 ≫ f)
  have b := tetra (cell 1 ≫ f)
  have c := tetra (cell 2 ≫ f)
  simp only [← Category.assoc, TrianglePrism.top, TrianglePrism.bottom, first_overlap,
    second_overlap, side01.1, side01.2, side02.1, side02.2, side12.1, side12.2] at a b c
  simp only [flux, ← Category.assoc]
  omega

private def diagram {n : ℕ} (x y : Fin (n + 1) →o Fin 2) : Data (Fin (n + 1)) where
  color := x
  tag _ _ := false
  diag _ := rfl
  area i j k := ((x k).val - ((x j).val : ℤ)) * ((y j).val - ((y i).val : ℤ))
  left := by intros; simp
  right := by intros; simp
  pure := by intro i j k _ e; simp [e]
  cocycle := by intros; simp only [Int.sub_mul, Int.mul_sub]; omega

private def square : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Q where
  app _ := ↾fun z ↦ diagram (stdSimplex.asOrderHom z.1) (stdSimplex.asOrderHom z.2)
  naturality := by intros; rfl

private lemma nonzero : flux ((β_ _ _).hom ≫ square) ≠ 0 := by
  unfold flux label
  simp only [SSet.yonedaEquiv_comp]
  change (0 : ℤ) - 1 ≠ 0
  decide

private lemma parallel {n : ℕ} (x : Fin (n + 1) →o Fin 2) :
    diagram x (OrderHom.const _ 0) = diagram x (OrderHom.const _ 1) := by
  apply Data.ext
  · rfl
  · rfl
  · funext i j k
    change (_ : ℤ) * ((0 : ℤ) - 0) = _ * ((1 : ℤ) - 1)
    simp

private lemma horizontal : ι₀ ≫ square = ι₁ ≫ square := by
  ext s z
  exact parallel (stdSimplex.asOrderHom z)

private def endo : arrows.Edge ((MonoidalClosed.curry square).app _ (stdSimplex.obj₀Equiv.symm 0))
    ((MonoidalClosed.curry square).app _ (stdSimplex.obj₀Equiv.symm 0)) :=
  Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry square))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
      rw [show SSet.yonedaEquiv (stdSimplex.δ.{0} (1 : Fin 2)) =
          stdSimplex.obj₀Equiv.symm 0 by
        rw [stdSimplex.δ_one_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
        simp])
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
      rw [show SSet.yonedaEquiv (stdSimplex.δ.{0} (0 : Fin 2)) =
          stdSimplex.obj₀Equiv.symm 1 by
        rw [stdSimplex.δ_zero_eq_const, ← Category.id_comp (SSet.const _), SSet.yonedaEquiv_comp]
        simp]
      rw [← horizontal_curry, ← horizontal_curry]
      exact congrArg (fun g ↦ SSet.unitHomEquiv _ (curry' g)) horizontal.symm)


private lemma flat (g : (Δ[2] : SSet.{0}) ⟶ Q)
    (h : stdSimplex.δ 0 ≫ g = stdSimplex.δ 2 ≫ g) : label g = 0 := by
  have e := congrArg SSet.yonedaEquiv h
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at e
  let d : Data (Fin 3) := SSet.yonedaEquiv g
  exact d.pure 0 1 2 (congrArg (fun a : Data (Fin 2) ↦ a.color 0) e.symm)
    (congrArg (fun a : Data (Fin 2) ↦ a.color 1) e.symm)

private lemma no_prism (f : prism.{0} ⟶ Q)
    (h : ∀ i : Fin 3, stdSimplex.δ i ▷ Δ[1] ≫ f = (β_ _ _).hom ≫ square) : False := by
  have ht : label (ι₁ ≫ f) = 0 := by
    apply flat
    rw [← Category.assoc, ← Category.assoc, ← ι₁_comp, ← ι₁_comp, Category.assoc,
      Category.assoc, h, h]
  have hb : label (ι₀ ≫ f) = 0 := by
    apply flat
    rw [← Category.assoc, ← Category.assoc, ← ι₀_comp, ← ι₀_comp, Category.assoc,
      Category.assoc, h, h]
  have e := prism_flux f
  rw [ht, hb, h, h, h] at e
  exact nonzero (by omega)

private lemma nonidempotent : homMk endo ≫ homMk endo ≠ homMk endo := by
  intro e
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq e
  apply no_prism ((β_ _ _).hom ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm t.simplex))
  intro i
  have ht : arrows.δ i t.simplex = endo.edge := by
    fin_cases i
    · exact t.d₀
    · exact t.d₁
    · exact t.d₂
  rw [← Category.assoc, BraidedCategory.braiding_naturality_left, Category.assoc,
    ← MonoidalClosed.uncurry_natural_left, stdSimplex.δ_comp_yonedaEquiv_symm, ht]
  change _ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv (MonoidalClosed.curry square))) = _
  rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]

private lemma constant (i : Fin 2) {x : Q _⦋0⦌} (e : Q.Edge x x)
    (h : e.edge = SSet.yonedaEquiv (leftCylinderEndpoint i Δ[1] ≫ square)) :
    e = Edge.id x := by
  apply Edge.ext
  change e.edge = Q.σ 0 x
  refine Eq.trans ?_ (congrArg (Q.σ 0) e.src_eq)
  rw [h]
  apply Data.ext
  · rfl
  · rfl
  · funext u v w
    change ((i.val : ℤ) - i.val) * _ = ((i.val : ℤ) - i.val) * _
    simp

private lemma endpoint (i : Fin 2) :
    (mapHomotopyCategory (arrowEndpoint Q i)).map (homMk endo) = 𝟙 _ := by
  rw [mapHomotopyCategory_map_homMk, constant i (endo.map (arrowEndpoint Q i)) ?_,
    HomotopyCategory.homMk_id]
  · rfl
  change (arrowEndpoint Q i).app _ (SSet.yonedaEquiv (MonoidalClosed.curry square)) = _
  rw [← SSet.yonedaEquiv_comp, curry_arrowEndpoint]

/-- The endosquare has identity vertical edges but nonzero flux. Faithfulness
would force it to be idempotent, contrary to the prism computation. -/
theorem not_faithful : ¬ (comparison Q).Faithful := by
  intro hf
  apply nonidempotent
  apply (comparison Q).map_injective
  have e : (comparison Q).map (homMk endo) = 𝟙 _ :=
    Arrow.hom_ext _ _ (endpoint 0) (endpoint 1)
  rw [Functor.map_comp, e, Category.id_comp]

/-- Both failures in Elements 3.1.1 and Exercise 3.1.i occur for the same Q. -/
theorem counterexample :
    ∃ (X : SSet.{0}), X.Quasicategory ∧ ¬ Function.Injective (comparison X).obj ∧
      ¬ (comparison X).Faithful :=
  ⟨Q, inferInstance, not_injective, not_faithful⟩

end

end LeanFormalizations.Quasicategories.ArrowComparisonCounterexample
