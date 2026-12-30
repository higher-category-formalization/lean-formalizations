module

public import LeanFormalizations.Quasicategories.SimplicialLoopSpaces
import all LeanFormalizations.Quasicategories.SimplicialLoopSpaces
import all LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Based maps of strict simplicial loop spaces

The cylinder mapping fiber sends a based simplicial map to a based map of loop
spaces. On connected components this is a homomorphism for the chronological
multiplication of Cisinski §3.8.1.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SimplicialLoopSpaces

universe u

noncomputable section

/-- Postcomposition on actual loop cylinders, with the specified image basepoint. -/
@[expose]
def loopMap {X Y : SSet.{u}} (f : X ⟶ Y)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (hf : f.app _ x = y) :
    loopSpace x ⟶ loopSpace y := by
  subst y
  exact cylinderMappingFiberMap f x x

theorem loopMap_homEquiv {X Y T : SSet.{u}} (f : X ⟶ Y)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (hf : f.app _ x = y) (k : T ⟶ loopSpace x) :
    (cylinderMappingFiberHomEquiv y y (k ≫ loopMap f hf)).val =
      (cylinderMappingFiberHomEquiv x x k).val ≫ f := by
  subst y
  exact cylinderMappingFiberMap_homEquiv f x x k

theorem loopMap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (hf : f.app _ x = y) (hg : g.app _ y = z) :
    loopMap f hf ≫ loopMap g hg =
      loopMap (f ≫ g) (show g.app _ (f.app _ x) = z from (congrArg (g.app _) hf).trans hg) := by
  apply (cylinderMappingFiberHomEquiv z z).injective
  apply Subtype.ext
  rw [loopMap_homEquiv, ← Category.id_comp (loopMap f hf), loopMap_homEquiv,
    ← Category.id_comp (loopMap (f ≫ g) _), loopMap_homEquiv, Category.assoc]

theorem loopMap_id {X : SSet.{u}} (x : X _⦋0⦌) :
    loopMap (𝟙 X) (x := x) (y := x) rfl = 𝟙 (loopSpace x) := by
  apply (cylinderMappingFiberHomEquiv x x).injective
  apply Subtype.ext
  rw [← Category.id_comp (loopMap (𝟙 X) _), loopMap_homEquiv, Category.comp_id]

@[simp]
theorem loopMap_basepoint {X Y : SSet.{u}} (f : X ⟶ Y)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (hf : f.app _ x = y) :
    (loopMap f hf).app _ (loopBasepoint x) = loopBasepoint y := by
  subst y
  apply (cylinderMappingFiberVertexEquiv _ _).injective
  rw [show loopMap f rfl = cylinderMappingFiberMap f x x from rfl,
    cylinderMappingFiberVertexEquiv_naturality, loopBasepoint_edge, loopBasepoint_edge]
  apply Edge.ext
  change f.app _ (X.σ 0 x) = Y.σ 0 (f.app _ x)
  exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ (n := 0) 0).op) x

/-- The induced homomorphism on the §3.8.1 fundamental groups. -/
@[expose]
def fundamentalGroupMap {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (hf : f.app _ x = y) :
    homotopyGroup x 0 →* homotopyGroup y 0 where
  toFun := mapπ₀ (loopMap f hf)
  map_one' := by
    change mapπ₀ (loopMap f hf) (1 : homotopyGroup x 0) = (1 : homotopyGroup y 0)
    rw [homotopyGroup_one_eq_basepoint x 0, homotopyGroup_one_eq_basepoint y 0]
    change π₀.mk ((loopMap f hf).app _ (loopBasepoint x)) = π₀.mk (loopBasepoint y)
    exact congrArg π₀.mk (loopMap_basepoint f hf)
  map_mul' a b := by
    subst y
    let F : homotopyGroup x 0 → homotopyGroup (f.app _ x) 0 :=
      mapπ₀ (cylinderMappingFiberMap f x x)
    change F (a * b) = F a * F b
    apply (homotopyGroupEquiv (f.app _ x) 0).injective
    have h (c : homotopyGroup x 0) :
        homotopyGroupEquiv (f.app _ x) 0 (F c) =
          (mapHomotopyCategory f).map (homotopyGroupEquiv x 0 c) :=
      cylinderMappingFiberComponentsEquiv_naturality f x x c
    rw [homotopyGroupEquiv_mul (f.app _ x) 0 (F a) (F b), h, h, h,
      homotopyGroupEquiv_mul x 0 a b]
    exact (mapHomotopyCategory f).map_comp _ _

/-- The group homomorphism takes components of the actual based loop map. -/
theorem fundamentalGroupMap_apply {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (hf : f.app _ x = y) (a : homotopyGroup x 0) :
    fundamentalGroupMap f hf a = mapπ₀ (loopMap f hf) a := rfl

@[simp]
theorem fundamentalGroupMap_id {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌) :
    fundamentalGroupMap (𝟙 X) (x := x) (y := x) rfl = MonoidHom.id (homotopyGroup x 0) := by
  apply MonoidHom.ext
  intro a
  change mapπ₀ (loopMap (𝟙 X) (x := x) (y := x) rfl) a = a
  rw [loopMap_id]
  exact mapπ₀_id_apply a

theorem fundamentalGroupMap_comp {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [Z.KanComplex] (f : X ⟶ Y) (g : Y ⟶ Z)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌} (hf : f.app _ x = y) (hg : g.app _ y = z) :
    (fundamentalGroupMap g hg).comp (fundamentalGroupMap f hf) =
      fundamentalGroupMap (f ≫ g)
        (show g.app _ (f.app _ x) = z from (congrArg (g.app _) hf).trans hg) := by
  apply MonoidHom.ext
  intro a
  change mapπ₀ (loopMap g hg) (mapπ₀ (loopMap f hf) a) = mapπ₀ (loopMap (f ≫ g) _) a
  exact (mapπ₀_comp_apply (loopMap f hf) (loopMap g hg) a).symm.trans
    (congrArg (fun k : loopSpace x ⟶ loopSpace z ↦ mapπ₀ k a) (loopMap_comp f g hf hg))

/-- The constant family at the loop basepoint represents the constant cylinder. -/
theorem loopBasepoint_constant_run {X T : SSet.{u}} (x : X _⦋0⦌) :
    (cylinderMappingFiberHomEquiv x x (SSet.const (X := T) (loopBasepoint x))).val =
      SSet.const x := by
  let v := loopBasepoint x
  let mapPoint : (𝟙_ SSet.{u}) ⟶ loopSpace x := (SSet.unitHomEquiv _).symm v
  have hp : mapPoint = SSet.const v := rfl
  have edgeEq := vertexEdge_edge_eq v
  change (cylinderMappingFiberVertexEquiv x x (loopBasepoint x)).edge = _ at edgeEq
  rw [loopBasepoint_edge, Edge.id_edge] at edgeEq
  have h : (ρ_ (Δ[1] : SSet.{u})).inv ≫
      (cylinderMappingFiberHomEquiv x x mapPoint).val = SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [← edgeEq]
    calc
      X.σ 0 x = SSet.yonedaEquiv (stdSimplex.σ 0 ≫ (SSet.const x : Δ[0] ⟶ X)) := by
        rw [stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      _ = _ := congrArg SSet.yonedaEquiv (SSet.comp_const _ _)
  have hRun : (cylinderMappingFiberHomEquiv x x mapPoint).val = SSet.const x := by
    apply (cancel_epi (ρ_ (Δ[1] : SSet.{u})).inv).mp
    rw [h, SSet.comp_const]
  have hconst : SSet.const (X := T) (loopBasepoint x) =
      CartesianMonoidalCategory.toUnit T ≫ mapPoint := by
    rw [hp, SSet.comp_const]
  rw [hconst, cylinderMappingFiberHomEquiv_naturality, hRun, SSet.comp_const]

theorem const_at_vertex {X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (SSet.const (X := X) y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [SimplexCategory.const_eq_id, op_id]
  exact ConcreteCategory.congr_hom (Y.map_id _) y

/-- Looping a constant map gives the constant family at the target identity loop. -/
theorem loopMap_const {X Y : SSet.{u}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    loopMap (SSet.const (X := X) y) (const_at_vertex x y) = SSet.const (loopBasepoint y) := by
  apply (cylinderMappingFiberHomEquiv y y).injective
  apply Subtype.ext
  rw [← Category.id_comp (loopMap (SSet.const (X := X) y) (const_at_vertex x y)),
    loopMap_homEquiv, SSet.comp_const, loopBasepoint_constant_run]

/-- A constant based map induces the trivial homomorphism on fundamental groups. -/
theorem fundamentalGroupMap_const {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (x : X _⦋0⦌) (y : Y _⦋0⦌) (a : homotopyGroup x 0) :
    fundamentalGroupMap (SSet.const (X := X) y) (const_at_vertex x y) a = 1 := by
  rw [fundamentalGroupMap_apply, loopMap_const]
  have h := homotopyGroup_one_eq_basepoint y 0
  change (1 : homotopyGroup y 0) = π₀.mk (loopBasepoint y) at h
  rw [h]
  induction a using π₀.rec with
  | mk v =>
    change π₀.mk ((SSet.const (loopBasepoint y)).app _ v) = π₀.mk (loopBasepoint y)
    exact congrArg π₀.mk (const_at_vertex v (loopBasepoint y))

end

end LeanFormalizations.Quasicategories.SimplicialLoopSpaces
