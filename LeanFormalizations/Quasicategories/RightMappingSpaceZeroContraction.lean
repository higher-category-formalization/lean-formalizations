module

public import LeanFormalizations.Quasicategories.RightMappingSpaceFinal
public import LeanFormalizations.Quasicategories.ZeroEdges
public import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism

/-!
# Contractions at zero vertices

Boundary lifting makes the terminal map lift against every monomorphism.
For the right mapping simplicial set from or toward a zero vertex, this
extends a cylinder map prescribed on both endpoints and on the cylinder
of the chosen zero edge. The contraction fixes that basepoint. See
Lurie, *Higher Algebra*, Definition 1.1.1.6, and Cnossen, *Stable
Homotopy Theory and Higher Algebra*, Definition 1.7.7 and Lemma 4.1.7.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem boundaryOne_constant {n : SimplexCategoryᵒᵖ}
    {s : (Δ[1] : SSet.{u}).obj n} (hs : s ∈ (SSet.boundary 1).obj n) :
    ∀ j, SSet.stdSimplex.asOrderHom s j = SSet.stdSimplex.asOrderHom s 0 := by
  classical
  have h : ¬Function.Surjective (SSet.stdSimplex.asOrderHom s) := hs
  rw [Function.Surjective, not_forall] at h
  obtain ⟨i, hi⟩ := h
  intro j
  have excludes (k : Fin (n.unop.len + 1)) : SSet.stdSimplex.asOrderHom s k ≠ i :=
    fun eq ↦ hi ⟨k, eq⟩
  have zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> decide
  rcases zero_or_one i with rfl | rfl
  · exact ((zero_or_one _).resolve_left (excludes j)).trans
      ((zero_or_one _).resolve_left (excludes 0)).symm
  · exact ((zero_or_one _).resolve_right (excludes j)).trans
      ((zero_or_one _).resolve_right (excludes 0)).symm

private theorem const_app_eq_self_of_mem {W : SSet.{u}} {v : W _⦋0⦌} {n}
    {w : W.obj n} (hw : w ∈ (SSet.Subcomplex.ofSimplex v).obj n) :
    (SSet.const (X := W) v).app n w = w := by
  obtain ⟨f, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff v w).1 hw
  obtain rfl := Subsingleton.elim f (n.unop.const _ 0)
  rfl

private abbrev pointedCylinderBoundary {W : SSet.{u}} (v : W _⦋0⦌) :
    (W ⊗ (Δ[1] : SSet.{u})).Subcomplex :=
  (SSet.Subcomplex.ofSimplex v).unionProd (SSet.boundary 1)

private def pointedCylinderBoundaryMap {W : SSet.{u}} (v : W _⦋0⦌) :
    (pointedCylinderBoundary v : SSet.{u}) ⟶ W where
  app n := ↾fun s ↦ if SSet.stdSimplex.asOrderHom s.val.2 0 = 0 then s.val.1
    else (SSet.const (X := W) v).app n s.val.1
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro s
    change (if SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f s.val.2) 0 = 0
      then W.map f s.val.1 else (SSet.const (X := W) v).app n (W.map f s.val.1)) =
      W.map f (if SSet.stdSimplex.asOrderHom s.val.2 0 = 0 then s.val.1
        else (SSet.const (X := W) v).app m s.val.1)
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ s.val).1 s.property with hb | hv
    · have same : SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f s.val.2) 0 =
          SSet.stdSimplex.asOrderHom s.val.2 0 := boundaryOne_constant hb _
      rw [same]
      split_ifs
      · rfl
      · exact ConcreteCategory.congr_hom ((SSet.const (X := W) v).naturality f) s.val.1
    · have hmv := const_app_eq_self_of_mem hv
      have hnv := const_app_eq_self_of_mem ((SSet.Subcomplex.ofSimplex v).map f hv)
      rw [hmv, hnv]
      simp

private theorem range_ι₀_le_pointedCylinderBoundary {W : SSet.{u}} (v : W _⦋0⦌) :
    SSet.Subcomplex.range (SSet.ι₀ : W ⟶ W ⊗ Δ[1]) ≤ pointedCylinderBoundary v := by
  intro n a ha
  obtain ⟨w, hw⟩ := ha
  rw [← hw]
  apply (SSet.Subcomplex.mem_unionProd_iff _ _ _).2
  left
  change ¬Function.Surjective (SSet.stdSimplex.asOrderHom ((SSet.ι₀.app n w).2))
  intro surj
  obtain ⟨k, hk⟩ := surj 1
  change (0 : Fin 2) = 1 at hk
  exact (by decide : (0 : Fin 2) ≠ 1) hk

private theorem range_ι₁_le_pointedCylinderBoundary {W : SSet.{u}} (v : W _⦋0⦌) :
    SSet.Subcomplex.range (SSet.ι₁ : W ⟶ W ⊗ Δ[1]) ≤ pointedCylinderBoundary v := by
  intro n a ha
  obtain ⟨w, hw⟩ := ha
  rw [← hw]
  apply (SSet.Subcomplex.mem_unionProd_iff _ _ _).2
  left
  change ¬Function.Surjective (SSet.stdSimplex.asOrderHom ((SSet.ι₁.app n w).2))
  intro surj
  obtain ⟨k, hk⟩ := surj 0
  change (1 : Fin 2) = 0 at hk
  exact (by decide : (1 : Fin 2) ≠ 0) hk

/-- If the terminal map lifts against the generating boundary inclusions,
the identity is simplicially homotopic to the constant map, relative to
the specified vertex. -/
theorem exists_pointedContraction_of_terminal_rlp {W : SSet.{u}} (v : W _⦋0⦌)
    (hW : SSet.modelCategoryQuillen.I.rlp (terminal.from W)) :
    Nonempty ((SSet.RelativeMorphism.ofSimplex₀ (𝟙 W) v v rfl).Homotopy
      (SSet.RelativeMorphism.const (y := v))) := by
  let A := pointedCylinderBoundary v
  have liftMono : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from W) := by
    rwa [SSet.rlp_monomorphisms]
  have : HasLiftingProperty A.ι (terminal.from W) := liftMono A.ι inferInstance
  let sq : CommSq (pointedCylinderBoundaryMap v) A.ι (terminal.from W)
      (terminal.from (W ⊗ Δ[1])) := ⟨Subsingleton.elim _ _⟩
  let i₀ := A.lift SSet.ι₀ (range_ι₀_le_pointedCylinderBoundary v)
  let i₁ := A.lift SSet.ι₁ (range_ι₁_le_pointedCylinderBoundary v)
  let iₚ := SSet.Subcomplex.unionProd.ι₂ (SSet.Subcomplex.ofSimplex v) (SSet.boundary 1)
  have e₀ : i₀ ≫ pointedCylinderBoundaryMap v = 𝟙 W := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro w
    change (if (0 : Fin 2) = 0 then w else (SSet.const (X := W) v).app n w) = w
    simp
  have e₁ : i₁ ≫ pointedCylinderBoundaryMap v = SSet.const v := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro w
    change (if (1 : Fin 2) = 0 then w else (SSet.const (X := W) v).app n w) =
      (SSet.const (X := W) v).app n w
    simp
  let P := SSet.Subcomplex.ofSimplex v
  let vP : (P : SSet.{u}) _⦋0⦌ := ⟨v, SSet.Subcomplex.mem_ofSimplex_obj v⟩
  have eₚ : iₚ ≫ pointedCylinderBoundaryMap v =
      fst (P : SSet.{u}) (Δ[1] : SSet.{u}) ≫ (SSet.const (X := (P : SSet.{u})) vP) ≫ P.ι := by
    rw [SSet.const_comp, SSet.comp_const]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro s
    change (if SSet.stdSimplex.asOrderHom s.2 0 = 0 then s.1.val
      else (SSet.const (X := W) v).app n s.1.val) =
        (SSet.const (X := W) v).app n s.1.val
    rw [const_app_eq_self_of_mem s.1.property]
    simp
  refine ⟨{ h := sq.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · rw [← SSet.Subcomplex.lift_ι SSet.ι₀ (range_ι₀_le_pointedCylinderBoundary v),
      Category.assoc, sq.fac_left]
    exact e₀
  · rw [← SSet.Subcomplex.lift_ι SSet.ι₁ (range_ι₁_le_pointedCylinderBoundary v),
      Category.assoc, sq.fac_left]
    exact e₁
  · rw [← SSet.Subcomplex.unionProd.ι₂_ι (SSet.Subcomplex.ofSimplex v) (SSet.boundary 1),
      Category.assoc, sq.fac_left]
    exact eₚ

/-- The right mapping simplicial set from a zero vertex contracts to the
chosen edge factoring through that zero vertex and fixes this edge. -/
theorem rightMappingSpace_pointedContraction_fromZero {X : SSet.{u}} [X.Quasicategory]
    {z : X _⦋0⦌} (hz : IsZero X z) (y : X _⦋0⦌) :
    let v := rightMappingSpaceZeroVertex hz z y
    Nonempty ((SSet.RelativeMorphism.ofSimplex₀ (𝟙 (rightMappingSpace z y)) v v rfl).Homotopy
      (SSet.RelativeMorphism.const (y := v))) :=
  exists_pointedContraction_of_terminal_rlp _ (rightMappingSpace_terminal_rlp_of_isInitial z y hz.1)

/-- The right mapping simplicial set toward a zero vertex contracts to the
chosen edge factoring through that zero vertex and fixes this edge. -/
theorem rightMappingSpace_pointedContraction_toZero {X : SSet.{u}} [X.Quasicategory]
    {z : X _⦋0⦌} (hz : IsZero X z) (x : X _⦋0⦌) :
    let v := rightMappingSpaceZeroVertex hz x z
    Nonempty ((SSet.RelativeMorphism.ofSimplex₀ (𝟙 (rightMappingSpace x z)) v v rfl).Homotopy
      (SSet.RelativeMorphism.const (y := v))) :=
  exists_pointedContraction_of_terminal_rlp _ (rightMappingSpace_terminal_rlp_of_isFinal x z hz.2)

end LeanFormalizations.Quasicategories
