module

public import LeanFormalizations.Quasicategories.FibrationDuality
public import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Monoidal

/-!
# The twisted-arrow endpoint map

The edgewise subdivision uses the ordered sum of each ordinal with its
opposite. See Lurie, Higher Algebra, Construction 5.2.1.1.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

noncomputable section

/-- The ordered sum of each simplex ordinal with its reversed copy. -/
@[expose, implicit_reducible]
def twistedArrowOrdinal : SimplexCategory ⥤ SimplexCategory where
  obj d := tensorObjOf d d
  map f := tensorHomOf f (SimplexCategory.rev.map f)
  map_id d := by
    rw [SimplexCategory.rev.map_id]
    exact tensor_id (.of d) (.of d)
  map_comp {d e k} f g := by
    rw [SimplexCategory.rev.map_comp]
    exact (tensorHom_comp_tensorHom
      (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      (z₁ := .of k) (z₂ := .of k) f (SimplexCategory.rev.map f) g
      (SimplexCategory.rev.map g)).symm

/-- Edgewise subdivision with the source block followed by the reversed target block. -/
@[expose, implicit_reducible]
def twistedArrow (X : SSet.{u}) : SSet.{u} := twistedArrowOrdinal.op ⋙ X

/-- Restriction to the first block of a twisted arrow simplex. -/
@[expose]
def twistedArrowSource (X : SSet.{u}) : twistedArrow X ⟶ X where
  app d := X.map (inl' d.unop d.unop).op
  naturality {d e} f := by
    change X.map (twistedArrowOrdinal.map f.unop).op ≫ X.map (inl' e.unop e.unop).op =
      X.map (inl' d.unop d.unop).op ≫ X.map f
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun a ↦ X.map a.op)
      (inl_comp_tensorHom (x₁ := .of e.unop) (x₂ := .of e.unop)
        (y₁ := .of d.unop) (y₂ := .of d.unop) f.unop (SimplexCategory.rev.map f.unop))

/-- Restriction to the second block, with its opposite simplex operators. -/
@[expose]
def twistedArrowTarget (X : SSet.{u}) : twistedArrow X ⟶ X.op where
  app d := ↾fun a ↦ SSet.opObjEquiv.symm (X.map (inr' d.unop d.unop).op a)
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro a
    change SSet.opObjEquiv.symm (X.map (inr' e.unop e.unop).op
      (X.map (twistedArrowOrdinal.map f.unop).op a)) =
      X.op.map f (SSet.opObjEquiv.symm (X.map (inr' d.unop d.unop).op a))
    rw [SSet.op_map, Equiv.apply_symm_apply]
    apply congrArg SSet.opObjEquiv.symm
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun g ↦ X.map g.op a)
      (inr_comp_tensorHom (x₁ := .of e.unop) (x₂ := .of e.unop)
        (y₁ := .of d.unop) (y₂ := .of d.unop) f.unop (SimplexCategory.rev.map f.unop))

/-- The endpoint projection of the actual twisted-arrow simplicial set. -/
def twistedArrowProjection (X : SSet.{u}) : twistedArrow X ⟶ X ⨯ X.op :=
  prod.lift (twistedArrowSource X) (twistedArrowTarget X)

/-- The first projection restricts to the source block. -/
@[reassoc]
theorem twistedArrowProjection_fst (X : SSet.{u}) :
    twistedArrowProjection X ≫ prod.fst = twistedArrowSource X :=
  prod.lift_fst _ _

/-- The second projection restricts to the opposite target block. -/
@[reassoc]
theorem twistedArrowProjection_snd (X : SSet.{u}) :
    twistedArrowProjection X ≫ prod.snd = twistedArrowTarget X :=
  prod.lift_snd _ _

/-- The first restriction acts on simplices by the inclusion of the first block. -/
theorem twistedArrowSource_app (X : SSet.{u}) {d : SimplexCategory}
    (a : X.obj (op (twistedArrowOrdinal.obj d))) :
    (twistedArrowSource X).app (op d) a = X.map (inl' d d).op a :=
  rfl

/-- On underlying simplices, the second restriction uses the inclusion of the second block. -/
theorem twistedArrowTarget_app (X : SSet.{u}) {d : SimplexCategory}
    (a : X.obj (op (twistedArrowOrdinal.obj d))) :
    SSet.opObjEquiv ((twistedArrowTarget X).app (op d) a) = X.map (inr' d d).op a :=
  Equiv.apply_symm_apply _ _

/-- At a vertex the first and second restrictions are the source and target of the edge. -/
theorem twistedArrow_endpoints {X : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (twistedArrowSource X).app (op ⦋0⦌) e.edge = x ∧
      SSet.opObjEquiv ((twistedArrowTarget X).app (op ⦋0⦌) e.edge) = y := by
  have hl : inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 1 := by decide
  have hr : inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ 0 := by decide
  constructor
  · change X.map (inl' ⦋0⦌ ⦋0⦌).op e.edge = x
    rw [hl]
    exact e.src_eq
  · change SSet.opObjEquiv (SSet.opObjEquiv.symm (X.map (inr' ⦋0⦌ ⦋0⦌).op e.edge)) = y
    rw [Equiv.apply_symm_apply, hr]
    exact e.tgt_eq

end

end LeanFormalizations.Quasicategories
