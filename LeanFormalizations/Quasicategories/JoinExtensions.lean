module

public import LeanFormalizations.Quasicategories.SimplicialJoin
public import Mathlib.CategoryTheory.Yoneda

/-!
# The simplicial set of join extensions

A simplex is a map from a join of a fixed diagram shape and a standard simplex
that extends the diagram. Restriction to the standard simplex gives the projection.
The two choices of join order give the undercategory and the overcategory as in HTT §1.2.9.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {K X : SSet.{u}}

/-- The simplicial set of extensions of `p` along the left inclusions `K ⟶ K ⋆ Δ[n]`. -/
def joinExtensions (p : K ⟶ X) : SSet.{u} :=
  (SSet.stdSimplex ⋙ simplicialJoinUnderLeft K).op ⋙ yoneda.obj (Under.mk p)

/-- The simplices of `joinExtensions p` are the maps whose restriction to `K` is `p`. -/
def joinExtensionsSimplexEquiv (p : K ⟶ X) (n : SimplexCategory) :
    (joinExtensions p).obj (op n) ≃
      { f : simplicialJoin K (SSet.stdSimplex.obj n) ⟶ X //
        simplicialJoinInl K (SSet.stdSimplex.obj n) ≫ f = p } where
  toFun f := ⟨f.right, Under.w f⟩
  invFun f := Under.homMk f.val f.property
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- Restriction of a join extension to its free simplex. -/
def joinExtensionsProjection (p : K ⟶ X) : joinExtensions p ⟶ X where
  app d := ↾fun f ↦ SSet.yonedaEquiv (simplicialJoinInr K (SSet.stdSimplex.obj d.unop) ≫ f.right)
  naturality {d e} h := by
    apply ConcreteCategory.hom_ext
    intro f
    change Under.mk (simplicialJoinInl K (SSet.stdSimplex.obj d.unop)) ⟶ Under.mk p at f
    change SSet.yonedaEquiv
        (simplicialJoinInr K (SSet.stdSimplex.obj e.unop) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ SSet.stdSimplex.map h.unop) ≫ f.right) =
      X.map h.unop.op (SSet.yonedaEquiv (simplicialJoinInr K (SSet.stdSimplex.obj d.unop) ≫ f.right))
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, SSet.yonedaEquiv_naturality]

/-- The simplicial set of extensions of `p` along the right inclusions `K ⟶ Δ[n] ⋆ K`. -/
def leftJoinExtensions (p : K ⟶ X) : SSet.{u} :=
  (SSet.stdSimplex ⋙ simplicialJoinUnderRight K).op ⋙ yoneda.obj (Under.mk p)

/-- The simplices of `leftJoinExtensions p` are the maps whose restriction to `K` is `p`. -/
def leftJoinExtensionsSimplexEquiv (p : K ⟶ X) (n : SimplexCategory) :
    (leftJoinExtensions p).obj (op n) ≃
      { f : simplicialJoin (SSet.stdSimplex.obj n) K ⟶ X //
        simplicialJoinInr (SSet.stdSimplex.obj n) K ≫ f = p } where
  toFun f := ⟨f.right, Under.w f⟩
  invFun f := Under.homMk f.val f.property
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- Restriction of a left join extension to its free simplex. -/
def leftJoinExtensionsProjection (p : K ⟶ X) : leftJoinExtensions p ⟶ X where
  app d := ↾fun f ↦ SSet.yonedaEquiv (simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫ f.right)
  naturality {d e} h := by
    apply ConcreteCategory.hom_ext
    intro f
    change Under.mk (simplicialJoinInr (SSet.stdSimplex.obj d.unop) K) ⟶ Under.mk p at f
    change SSet.yonedaEquiv
        (simplicialJoinInl (SSet.stdSimplex.obj e.unop) K ≫
          simplicialJoinBifunctor.map (SSet.stdSimplex.map h.unop ×ₘ 𝟙 K) ≫ f.right) =
      X.map h.unop.op (SSet.yonedaEquiv (simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫ f.right))
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, SSet.yonedaEquiv_naturality]

/-- Postcomposition makes the undercategory projection functorial in the fixed diagram. -/
def joinExtensionsArrow (K : SSet.{u}) : Under K ⥤ Arrow SSet.{u} where
  obj p := Arrow.mk (joinExtensionsProjection p.hom)
  map {p q} f := Arrow.homMk
    (Functor.whiskerLeft (SSet.stdSimplex ⋙ simplicialJoinUnderLeft K).op (yoneda.map f)) f.right (by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro s
      change Under.mk (simplicialJoinInl K (SSet.stdSimplex.obj d.unop)) ⟶ p at s
      change SSet.yonedaEquiv
          (simplicialJoinInr K (SSet.stdSimplex.obj d.unop) ≫ s.right ≫ f.right) =
        f.right.app d (SSet.yonedaEquiv (simplicialJoinInr K (SSet.stdSimplex.obj d.unop) ≫ s.right))
      rw [← Category.assoc, SSet.yonedaEquiv_comp])

/-- Postcomposition makes the overcategory projection functorial in the fixed diagram. -/
def leftJoinExtensionsArrow (K : SSet.{u}) : Under K ⥤ Arrow SSet.{u} where
  obj p := Arrow.mk (leftJoinExtensionsProjection p.hom)
  map {p q} f := Arrow.homMk
    (Functor.whiskerLeft (SSet.stdSimplex ⋙ simplicialJoinUnderRight K).op (yoneda.map f)) f.right (by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro s
      change Under.mk (simplicialJoinInr (SSet.stdSimplex.obj d.unop) K) ⟶ p at s
      change SSet.yonedaEquiv
          (simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫ s.right ≫ f.right) =
        f.right.app d (SSet.yonedaEquiv (simplicialJoinInl (SSet.stdSimplex.obj d.unop) K ≫ s.right))
      rw [← Category.assoc, SSet.yonedaEquiv_comp])

private theorem joinPoints_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl]
  congr 1
  ext i
  fin_cases i
  rfl

private theorem joinPoints_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  congr 1
  ext i
  fin_cases i
  rfl

/-- The first point of the join of two standard points is the source vertex of the edge. -/
theorem simplicialJoinStdIso_zero_zero_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (1 : Fin 2) :=
  joinPoints_inl

/-- The second point of the join of two standard points is the target vertex of the edge. -/
theorem simplicialJoinStdIso_zero_zero_inr :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      SSet.stdSimplex.δ (0 : Fin 2) :=
  joinPoints_inr

private theorem not_reversesWalkingArrow (f : (Δ[1] : SSet.{u}) ⟶ Δ[1])
    (h₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ f = SSet.stdSimplex.δ (0 : Fin 2))
    (h₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ f = SSet.stdSimplex.δ (1 : Fin 2)) : False := by
  let g := SSet.stdSimplex.preimage f
  have hg : SSet.stdSimplex.map g = f := SSet.stdSimplex.map_preimage f
  have g₀ : SimplexCategory.δ (1 : Fin 2) ≫ g = SimplexCategory.δ (0 : Fin 2) :=
    SSet.stdSimplex.{u}.map_injective (by rw [Functor.map_comp, hg]; exact h₀)
  have g₁ : SimplexCategory.δ (0 : Fin 2) ≫ g = SimplexCategory.δ (1 : Fin 2) :=
    SSet.stdSimplex.{u}.map_injective (by rw [Functor.map_comp, hg]; exact h₁)
  have zero : g.toOrderHom 0 = 1 := congrArg (fun h : ⦋0⦌ ⟶ ⦋1⦌ ↦ h.toOrderHom 0) g₀
  have one : g.toOrderHom 1 = 0 := congrArg (fun h : ⦋0⦌ ⟶ ⦋1⦌ ↦ h.toOrderHom 0) g₁
  have h := g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [zero, one] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

-- The forward arrow extends the source vertex and projects to its target.
example : ∃ q : (joinExtensions (SSet.stdSimplex.{u}.δ (1 : Fin 2))) _⦋0⦌,
    (joinExtensionsProjection _).app (op ⦋0⦌) q =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) := by
  refine ⟨(joinExtensionsSimplexEquiv _ ⦋0⦌).symm ⟨(simplicialJoinStdIso 0 0).hom,
    joinPoints_inl⟩, ?_⟩
  exact congrArg SSet.yonedaEquiv joinPoints_inr

-- An extension in the reverse direction would reverse the order of the two vertices.
example : ¬ ∃ q : (joinExtensions (SSet.stdSimplex.{u}.δ (0 : Fin 2))) _⦋0⦌,
    (joinExtensionsProjection _).app (op ⦋0⦌) q =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) := by
  rintro ⟨q, hq⟩
  let e := simplicialJoinStdIso.{u} 0 0
  let extension := joinExtensionsSimplexEquiv _ ⦋0⦌ q
  let f := e.inv ≫ extension.val
  have h₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ f = SSet.stdSimplex.δ (0 : Fin 2) := by
    dsimp only [f, e]
    rw [← joinPoints_inl, Category.assoc, Iso.hom_inv_id_assoc]
    exact extension.property
  have h₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ f = SSet.stdSimplex.δ (1 : Fin 2) := by
    calc
      _ = (simplicialJoinInr Δ[0] Δ[0] ≫ e.hom) ≫ f :=
        congrArg (fun v ↦ v ≫ f) joinPoints_inr.symm
      _ = simplicialJoinInr Δ[0] Δ[0] ≫ extension.val := by
        dsimp only [f]
        rw [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := SSet.yonedaEquiv.injective hq
  exact not_reversesWalkingArrow f h₀ h₁

-- The forward arrow extends the target vertex and projects to its source.
example : ∃ q : (leftJoinExtensions (SSet.stdSimplex.{u}.δ (0 : Fin 2))) _⦋0⦌,
    (leftJoinExtensionsProjection _).app (op ⦋0⦌) q =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 2)) := by
  refine ⟨(leftJoinExtensionsSimplexEquiv _ ⦋0⦌).symm ⟨(simplicialJoinStdIso 0 0).hom,
    joinPoints_inr⟩, ?_⟩
  exact congrArg SSet.yonedaEquiv joinPoints_inl

example : ¬ ∃ q : (leftJoinExtensions (SSet.stdSimplex.{u}.δ (1 : Fin 2))) _⦋0⦌,
    (leftJoinExtensionsProjection _).app (op ⦋0⦌) q =
      SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2)) := by
  rintro ⟨q, hq⟩
  let e := simplicialJoinStdIso.{u} 0 0
  let extension := leftJoinExtensionsSimplexEquiv _ ⦋0⦌ q
  let f := e.inv ≫ extension.val
  have h₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ f = SSet.stdSimplex.δ (0 : Fin 2) := by
    calc
      _ = (simplicialJoinInl Δ[0] Δ[0] ≫ e.hom) ≫ f :=
        congrArg (fun v ↦ v ≫ f) joinPoints_inl.symm
      _ = simplicialJoinInl Δ[0] Δ[0] ≫ extension.val := by
        dsimp only [f]
        rw [Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := SSet.yonedaEquiv.injective hq
  have h₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ f = SSet.stdSimplex.δ (1 : Fin 2) := by
    dsimp only [f, e]
    rw [← joinPoints_inr, Category.assoc, Iso.hom_inv_id_assoc]
    exact extension.property
  exact not_reversesWalkingArrow f h₀ h₁

end

end LeanFormalizations.Quasicategories
