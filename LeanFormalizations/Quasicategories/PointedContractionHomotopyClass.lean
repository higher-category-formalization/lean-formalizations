module

public import LeanFormalizations.Quasicategories.FinalVertexRightAnodyne
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# A point contraction with identity homotopy class

Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 4.3.10.
This proof rectifies the homotopy relative to the point by filling a prescribed
relative inner horn, then applies right anodyneness of a pointed contraction.
The prescribed 2-simplex at the point uses the homotopy category of the
original simplicial set, not an equality of actual edges.
-/

noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial
universe u

namespace LeanFormalizations.Quasicategories

private theorem compStruct_of_homotopyIdentity {X : SSet.{u}} [X.Quasicategory]
    {v : X _⦋0⦌} (e : SSet.Edge v v)
    (he : SSet.HomotopyCategory.homMk e = 𝟙 (SSet.HomotopyCategory.mk v)) :
    Nonempty (SSet.Edge.CompStruct (SSet.Edge.id v) e (SSet.Edge.id v)) := by
  let F := toEdgeHomotopyCategory X
  have hF : F.map (SSet.HomotopyCategory.homMk e) =
      SSet.Truncated.HomotopyCategory₂.homMk e.toTruncated :=
    SSet.Truncated.HomotopyCategory.lift_map_homMk _ _
      (fun x ↦ SSet.Truncated.HomotopyCategory₂.homMk_id (.mk x))
      (fun t ↦ t.homotopyCategory₂_fac) e.toTruncated
  have he' : SSet.Truncated.HomotopyCategory₂.homMk e.toTruncated = 𝟙 _ := by
    exact hF.symm.trans ((congrArg (fun k ↦ F.map k) he).trans (CategoryTheory.Functor.map_id F _))
  have hc : SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id v).toTruncated ≫
      SSet.Truncated.HomotopyCategory₂.homMk e.toTruncated =
      SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id v).toTruncated := by
    rw [he', Category.comp_id]
  exact ⟨SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hc)⟩

private theorem cisinski4310_extend_relative_inner_triangle {X Y : SSet.{u}} [Y.Quasicategory]
    (P : X.Subcomplex) (a : X ⊗ (Λ[2, 1] : SSet.{u}) ⟶ Y)
    (b : (P : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) ⟶ Y)
    (w : (P.ι ▷ (Λ[2, 1] : SSet.{u})) ≫ a =
      ((P : SSet.{u}) ◁ (SSet.horn 2 1).ι) ≫ b) :
    ∃ H : X ⊗ (Δ[2] : SSet.{u}) ⟶ Y,
      (X ◁ (SSet.horn 2 1).ι) ≫ H = a ∧ (P.ι ▷ (Δ[2] : SSet.{u})) ≫ H = b := by
  let K := SSet.horn.{u} 2 1
  let A := P.unionProd K
  let po := SSet.Subcomplex.unionProd.isPushout P K
  let c : (A : SSet.{u}) ⟶ Y := po.desc a b w
  have hK : SSet.innerAnodyneExtensions K.ι :=
    SSet.innerAnodyneExtensions.horn_ι (by decide) (by decide)
  have ha : SSet.innerAnodyneExtensions A.ι := SSet.innerAnodyneExtensions_unionProd_ι P K hK
  have hY : SSet.innerFibrations (terminal.from Y) :=
    ((SSet.quasicategory_iff_innerFibration Y).1 inferInstance).mem
  let sq : CommSq c A.ι (terminal.from Y) (terminal.from (X ⊗ (Δ[2] : SSet.{u}))) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨L⟩ := ((ha _ hY).sq_hasLift sq).exists_lift
  refine ⟨L.l, ?_, ?_⟩
  · rw [← SSet.Subcomplex.unionProd.ι₁_ι P K, Category.assoc, L.fac_left]
    exact po.inl_desc a b w
  · rw [← SSet.Subcomplex.unionProd.ι₂_ι P K, Category.assoc, L.fac_left]
    exact po.inr_desc a b w

private theorem cisinski4310_fixed_long_edge {X : SSet.{u}} [X.Quasicategory] (v : X _⦋0⦌)
    (a : X ⊗ (Λ[2, 1] : SSet.{u}) ⟶ X)
    (b : (SSet.Subcomplex.ofSimplex v : SSet.{u}) ⊗ (Δ[2] : SSet.{u}) ⟶ X)
    (w : ((SSet.Subcomplex.ofSimplex v).ι ▷ (Λ[2, 1] : SSet.{u})) ≫ a =
      ((SSet.Subcomplex.ofSimplex v : SSet.{u}) ◁ (SSet.horn 2 1).ι) ≫ b)
    (u₀ u₁ : X ⟶ X ⊗ (Λ[2, 1] : SSet.{u}))
    (e₀ : SSet.ι₀ ≫ (X ◁ SSet.stdSimplex.δ (1 : Fin 3)) =
      u₀ ≫ (X ◁ (SSet.horn 2 1).ι))
    (e₁ : SSet.ι₁ ≫ (X ◁ SSet.stdSimplex.δ (1 : Fin 3)) =
      u₁ ≫ (X ◁ (SSet.horn 2 1).ι))
    (h₀ : u₀ ≫ a = 𝟙 X) (h₁ : u₁ ≫ a = SSet.const v)
    (hc : ((SSet.Subcomplex.ofSimplex v : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ b =
      SSet.const v) :
    rightAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) := by
  let P := SSet.Subcomplex.ofSimplex v
  let d : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.δ (1 : Fin 3)
  obtain ⟨H, hH, hP⟩ := cisinski4310_extend_relative_inner_triangle P a b w
  apply rightAnodyneExtensions_of_pointedContraction
  refine ⟨X ◁ d ≫ H, ?_, ?_, ?_⟩
  · change SSet.ι₀ ≫ (X ◁ d) ≫ H = 𝟙 X
    rw [← Category.assoc, e₀, Category.assoc, hH, h₀]
  · change SSet.ι₁ ≫ (X ◁ d) ≫ H = SSet.const v
    rw [← Category.assoc, e₁, Category.assoc, hH, h₁]
  · let vP : (P : SSet.{u}) _⦋0⦌ := ⟨v, SSet.Subcomplex.mem_ofSimplex_obj v⟩
    change (P.ι ▷ (Δ[1] : SSet.{u})) ≫ (X ◁ d) ≫ H =
      fst (P : SSet.{u}) (Δ[1] : SSet.{u}) ≫ SSet.const vP ≫ P.ι
    rw [← Category.assoc, ← whisker_exchange, Category.assoc, hP, hc,
      SSet.const_comp, SSet.comp_const]
    rfl

private theorem localPointInclusion_eq_const {X : SSet.{u}} (v : X _⦋0⦌) :
    (SSet.Subcomplex.ofSimplex v).ι = SSet.const v := by
  ext n x
  obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff v x.val).1 x.property
  have e := Subsingleton.elim f (n.unop.const _ 0)
  subst f
  exact hf.symm

private theorem localWhiskerEndpoint (X : SSet.{u}) :
    (X ◁ SSet.stdSimplex.δ (1 : Fin 2)) =
      fst X (Δ[0] : SSet.{u}) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerLeft_fst, Category.assoc]
    change fst X (Δ[0] : SSet.{u}) = fst X (Δ[0] : SSet.{u}) ≫
      (SSet.ι₀ ≫ fst X (Δ[1] : SSet.{u}))
    rw [SSet.ι₀_fst, Category.comp_id]
  · rw [whiskerLeft_snd, Category.assoc]
    change snd X (Δ[0] : SSet.{u}) ≫ SSet.stdSimplex.δ (1 : Fin 2) =
      fst X (Δ[0] : SSet.{u}) ≫ (SSet.ι₀ ≫ snd X (Δ[1] : SSet.{u}))
    rw [SSet.ι₀_snd, SSet.stdSimplex.δ_one_eq_const, SSet.comp_const, SSet.comp_const]

private abbrev localPointPath {X : SSet.{u}} (v : X _⦋0⦌)
    (a : SSet.Homotopy (𝟙 X) (SSet.const v)) : (Δ[1] : SSet.{u}) ⟶ X :=
  lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ a.h

private theorem cisinski4310_relative_horn_from_cylinder {X : SSet.{u}} (v : X _⦋0⦌)
    (a : SSet.Homotopy (𝟙 X) (SSet.const v))
    (hp : ∀ Y : SSet.{u}, IsPushout
      (Y ◁ SSet.stdSimplex.δ (0 : Fin 2)) (Y ◁ SSet.stdSimplex.δ (1 : Fin 2))
      (Y ◁ SSet.horn₂₁.ι₀₁) (Y ◁ SSet.horn₂₁.ι₁₂))
    (m : (Δ[2] : SSet.{u}) ⟶ X)
    (m01 : SSet.stdSimplex.δ (2 : Fin 3) ≫ m = SSet.const v)
    (m12 : SSet.stdSimplex.δ (0 : Fin 3) ≫ m = localPointPath v a)
    (m02 : SSet.stdSimplex.δ (1 : Fin 3) ≫ m = SSet.const v) :
    let P := SSet.Subcomplex.ofSimplex v
    let b := snd (P : SSet.{u}) (Δ[2] : SSet.{u}) ≫ m
    ∃ A : X ⊗ (Λ[2, 1] : SSet.{u}) ⟶ X,
      (X ◁ SSet.horn₂₁.ι₀₁) ≫ A = fst X (Δ[1] : SSet.{u}) ∧
      (X ◁ SSet.horn₂₁.ι₁₂) ≫ A = a.h ∧
      (P.ι ▷ (Λ[2, 1] : SSet.{u})) ≫ A =
        ((P : SSet.{u}) ◁ (SSet.horn 2 1).ι) ≫ b ∧
      ((P : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ b = SSet.const v := by
  dsimp only
  let P := SSet.Subcomplex.ofSimplex v
  let e := (SSet.horn.{u} 2 1).ι
  let i := P.ι
  let β := snd (P : SSet.{u}) (Δ[2] : SSet.{u}) ≫ m
  have j : (X ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ fst X (Δ[1] : SSet.{u}) =
      (X ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ a.h := by
    rw [whiskerLeft_fst, localWhiskerEndpoint X, Category.assoc]
    change fst X (Δ[0] : SSet.{u}) = fst X (Δ[0] : SSet.{u}) ≫ SSet.ι₀ ≫ a.h
    rw [a.h₀, Category.comp_id]
  let A := (hp X).desc _ _ j
  have A01 : (X ◁ SSet.horn₂₁.ι₀₁) ≫ A = fst X (Δ[1] : SSet.{u}) :=
    (hp X).inl_desc _ _ _
  have A12 : (X ◁ SSet.horn₂₁.ι₁₂) ≫ A = a.h :=
    (hp X).inr_desc _ _ _
  have J : i ▷ (Δ[1] : SSet.{u}) =
      snd (P : SSet.{u}) (Δ[1] : SSet.{u}) ≫
        lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [whiskerRight_fst, Category.assoc, lift_fst]
      change fst (P : SSet.{u}) (Δ[1] : SSet.{u}) ≫ (SSet.Subcomplex.ofSimplex v).ι = _
      rw [localPointInclusion_eq_const, SSet.comp_const, SSet.comp_const]
    · simp only [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  have g01 : SSet.horn₂₁.ι₀₁ ≫ e = SSet.stdSimplex.δ (2 : Fin 3) :=
    SSet.horn.ι_ι _ _ _
  have g12 : SSet.horn₂₁.ι₁₂ ≫ e = SSet.stdSimplex.δ (0 : Fin 3) :=
    SSet.horn.ι_ι _ _ _
  refine ⟨A, A01, A12, ?_, ?_⟩
  · change (i ▷ (Λ[2, 1] : SSet.{u})) ≫ A = ((P : SSet.{u}) ◁ e) ≫ β
    apply (hp (P : SSet.{u})).hom_ext
    · change ((P : SSet.{u}) ◁ SSet.horn₂₁.ι₀₁) ≫ (i ▷ (Λ[2, 1] : SSet.{u})) ≫ A =
        ((P : SSet.{u}) ◁ SSet.horn₂₁.ι₀₁) ≫ ((P : SSet.{u}) ◁ e) ≫ β
      rw [← Category.assoc, whisker_exchange, Category.assoc, A01, ← Category.assoc,
        ← whiskerLeft_comp, g01]
      dsimp only [β]
      rw [whiskerRight_fst, whiskerLeft_snd_assoc, m01]
      change fst (P : SSet.{u}) (Δ[1] : SSet.{u}) ≫ (SSet.Subcomplex.ofSimplex v).ι = _
      rw [localPointInclusion_eq_const, SSet.comp_const, SSet.comp_const]
    · change ((P : SSet.{u}) ◁ SSet.horn₂₁.ι₁₂) ≫ (i ▷ (Λ[2, 1] : SSet.{u})) ≫ A =
        ((P : SSet.{u}) ◁ SSet.horn₂₁.ι₁₂) ≫ ((P : SSet.{u}) ◁ e) ≫ β
      rw [← Category.assoc, whisker_exchange, Category.assoc, A12, ← Category.assoc,
        ← whiskerLeft_comp, g12]
      dsimp only [β, localPointPath]
      rw [whiskerLeft_snd_assoc, m12, J, Category.assoc]
  · change ((P : SSet.{u}) ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ β = SSet.const v
    dsimp only [β]
    rw [whiskerLeft_snd_assoc, m02, SSet.comp_const]

private theorem cisinski4310_original_cylinder_component {X : SSet.{u}} (v : X _⦋0⦌)
    (a : SSet.Homotopy (𝟙 X) (SSet.const v)) :
    ∃ e : SSet.Edge v v, SSet.yonedaEquiv.symm e.edge = localPointPath v a := by
  let p := localPointPath v a
  have d₀ : SSet.stdSimplex.δ (1 : Fin 2) ≫ p = SSet.const v := by
    have e : SSet.stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, SSet.comp_const, SSet.ι₀_fst, Category.comp_id]
      · simp only [Category.assoc, lift_snd, Category.comp_id, SSet.ι₀_snd, SSet.comp_const,
          SSet.stdSimplex.δ_one_eq_const]
    change SSet.stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ a.h = _
    rw [← Category.assoc, e, Category.assoc, a.h₀, Category.comp_id]
  have d₁ : SSet.stdSimplex.δ (0 : Fin 2) ≫ p = SSet.const v := by
    have e : SSet.stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) =
        (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, SSet.comp_const, SSet.ι₁_fst, Category.comp_id]
      · simp only [Category.assoc, lift_snd, Category.comp_id, SSet.ι₁_snd, SSet.comp_const,
          SSet.stdSimplex.δ_zero_eq_const]
    change SSet.stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ a.h = _
    rw [← Category.assoc, e, Category.assoc, a.h₁, SSet.comp_const]
  have hy (i : Fin 2) (h : SSet.stdSimplex.δ i ≫ p = SSet.const v) :
      X.δ i (SSet.yonedaEquiv p) = v := by
    apply (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm.injective
    rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, SSet.yonedaEquiv_symm_zero]
    exact h
  exact ⟨SSet.Edge.mk (SSet.yonedaEquiv p) (hy 1 d₀) (hy 0 d₁), Equiv.symm_apply_apply _ _⟩

private theorem cisinski4310_long_edge_endpoint_factorizations (X : SSet.{u}) :
    let f := (SSet.horn.{u} 2 1).ι
    let d := SSet.stdSimplex.{u}.δ (1 : Fin 3)
    SSet.ι₀ ≫ (X ◁ d) = (SSet.ι₀ ≫ (X ◁ SSet.horn₂₁.ι₀₁)) ≫ (X ◁ f) ∧
    SSet.ι₁ ≫ (X ◁ d) = (SSet.ι₁ ≫ (X ◁ SSet.horn₂₁.ι₁₂)) ≫ (X ◁ f) := by
  dsimp only
  have e₀ : SSet.horn₂₁.ι₀₁ ≫ (SSet.horn.{u} 2 1).ι = SSet.stdSimplex.δ (2 : Fin 3) :=
    SSet.horn.ι_ι _ _ _
  have e₁ : SSet.horn₂₁.ι₁₂ ≫ (SSet.horn.{u} 2 1).ι = SSet.stdSimplex.δ (0 : Fin 3) :=
    SSet.horn.ι_ι _ _ _
  constructor
  · rw [Category.assoc, ← whiskerLeft_comp, e₀]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, SSet.ι₀_fst]
    · simp only [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc, SSet.const_comp]
      all_goals rfl
  · rw [Category.assoc, ← whiskerLeft_comp, e₁]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, SSet.ι₁_fst]
    · simp only [Category.assoc, whiskerLeft_snd, SSet.ι₁_snd_assoc, SSet.const_comp]
      all_goals rfl

private theorem cisinski4310_product_horn_pushout (Y : SSet.{u}) : IsPushout
      (Y ◁ SSet.stdSimplex.δ (0 : Fin 2)) (Y ◁ SSet.stdSimplex.δ (1 : Fin 2))
      (Y ◁ SSet.horn₂₁.ι₀₁) (Y ◁ SSet.horn₂₁.ι₁₂) :=
  (tensorLeft Y).map_isPushout SSet.horn₂₁.isPushout

private theorem identityEdge_as_const {X : SSet.{u}} (v : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (SSet.Edge.id v).edge = SSet.const v := by
  rw [SSet.Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

/-- The component at the target point of a contraction to that point. -/
public def contractionEdgeAt {X : SSet.{u}} (v : X _⦋0⦌)
    (a : SSet.Homotopy (𝟙 X) (SSet.const v)) : SSet.Edge v v :=
  Classical.choose (cisinski4310_original_cylinder_component v a)

/-- The edge at the contraction point represents the restriction of the
original cylinder to that point. -/
public theorem contractionEdgeAt_yonedaEquiv_symm {X : SSet.{u}} (v : X _⦋0⦌)
    (a : SSet.Homotopy (𝟙 X) (SSet.const v)) :
    SSet.yonedaEquiv.symm (contractionEdgeAt v a).edge =
      lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ a.h :=
  Classical.choose_spec (cisinski4310_original_cylinder_component v a)

/-- If a contraction to a vertex has identity class at that vertex in the
homotopy category, then the vertex inclusion is right anodyne. -/
public theorem rightAnodyneExtensions_of_homotopyIdentityContraction
    {X : SSet.{u}} [X.Quasicategory] (v : X _⦋0⦌)
    (a : SSet.Homotopy (𝟙 X) (SSet.const v))
    (ha : SSet.HomotopyCategory.homMk (contractionEdgeAt v a) =
      𝟙 (SSet.HomotopyCategory.mk v)) :
    rightAnodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X) := by
  let e := contractionEdgeAt v a
  have he : SSet.yonedaEquiv.symm e.edge = localPointPath v a :=
    contractionEdgeAt_yonedaEquiv_symm v a
  obtain ⟨T⟩ := compStruct_of_homotopyIdentity e ha
  let μ : (Δ[2] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm T.simplex
  have h₀₁ : SSet.stdSimplex.δ (2 : Fin 3) ≫ μ = SSet.const v := by
    rw [show μ = _ from rfl, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, T.d₂, identityEdge_as_const]
  have h₁₂ : SSet.stdSimplex.δ (0 : Fin 3) ≫ μ = localPointPath v a := by
    rw [show μ = _ from rfl, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, T.d₀, he]
  have h₀₂ : SSet.stdSimplex.δ (1 : Fin 3) ≫ μ = SSet.const v := by
    rw [show μ = _ from rfl, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, T.d₁, identityEdge_as_const]
  obtain ⟨A, hA₀₁, hA₁₂, w, hlong⟩ :=
    cisinski4310_relative_horn_from_cylinder v a cisinski4310_product_horn_pushout μ h₀₁ h₁₂ h₀₂
  obtain ⟨E₀, E₁⟩ := cisinski4310_long_edge_endpoint_factorizations X
  let u₀ := SSet.ι₀ ≫ (X ◁ SSet.horn₂₁.ι₀₁)
  let u₁ := SSet.ι₁ ≫ (X ◁ SSet.horn₂₁.ι₁₂)
  apply cisinski4310_fixed_long_edge v A _ w u₀ u₁ E₀ E₁ _ _ hlong
  · change (SSet.ι₀ ≫ (X ◁ SSet.horn₂₁.ι₀₁)) ≫ A = 𝟙 X
    rw [Category.assoc, hA₀₁, SSet.ι₀_fst]
  · change (SSet.ι₁ ≫ (X ◁ SSet.horn₂₁.ι₁₂)) ≫ A = SSet.const v
    rw [Category.assoc, hA₁₂, a.h₁]

end LeanFormalizations.Quasicategories
