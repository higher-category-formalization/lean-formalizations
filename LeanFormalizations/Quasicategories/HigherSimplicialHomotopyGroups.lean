module

public import LeanFormalizations.Quasicategories.FixedVertexLoopComposition
public import LeanFormalizations.Quasicategories.SimplicialLoopMaps
import all LeanFormalizations.Quasicategories.SimplicialLoopSpaces
import all LeanFormalizations.Quasicategories.SimplicialComponentCategory
import LeanFormalizations.Quasicategories.FixedVertexSpineComponents
import LeanFormalizations.Quasicategories.CylinderMappingProduct
import LeanFormalizations.Quasicategories.SimplicialComponentCategory
import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
import Mathlib.GroupTheory.EckmannHilton

/-!
# Commutativity of higher simplicial homotopy groups

The looped binary composition and the ordinary composition of double loops give
interchanging operations on the actual double-loop components. The two strict
units on the binary spine composition give the unit equations for its looped
operation, as in Cisinski Proposition 3.8.2.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore
open scoped Simplicial LeanFormalizations.Quasicategories.SimplicialComponents

universe u

namespace LeanFormalizations.Quasicategories.SimplicialLoopSpaces

noncomputable section

/-- Two projected based loops recover the actual loop of a cartesian product. -/
def loopProductIso {X Y : SSet.{u}} (p : (X ⊗ Y) _⦋0⦌) :
    loopSpace p ≅ loopSpace ((fst X Y).app _ p) ⊗ loopSpace ((snd X Y).app _ p) :=
  @asIso _ _ _ _ (lift (cylinderMappingFiberMap (fst X Y) p p)
    (cylinderMappingFiberMap (snd X Y) p p)) (isIso_pair_paths p p)

/-- The projections identify the original fundamental group of a product with the product of groups. -/
def fundamentalGroupProduct {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [(X ⊗ Y).KanComplex] (p : (X ⊗ Y) _⦋0⦌) :
    homotopyGroup p 0 ≃*
      homotopyGroup ((fst X Y).app _ p) 0 × homotopyGroup ((snd X Y).app _ p) 0 := by
  let x := (fst X Y).app _ p
  let y := (snd X Y).app _ p
  let F := (fundamentalGroupMap (fst X Y) (x := p) (y := x) rfl).prod
    (fundamentalGroupMap (snd X Y) (x := p) (y := y) rfl)
  refine MulEquiv.ofBijective F ?_
  let e := (SSet.π₀Functor.mapIso (loopProductIso p)).toEquiv.trans
    (SimplicialComponents.π₀ProdEquiv (loopSpace x) (loopSpace y))
  have h : (F : homotopyGroup p 0 → homotopyGroup x 0 × homotopyGroup y 0) = e := by
    funext c
    induction c using π₀.rec with
    | mk v => rfl
  rw [h]
  exact e.bijective

theorem fundamentalGroupProduct_components {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [(X ⊗ Y).KanComplex] (p : (X ⊗ Y) _⦋0⦌) (c : homotopyGroup p 0) :
    fundamentalGroupProduct p c =
      SimplicialComponents.π₀ProdEquiv _ _ (mapπ₀ (loopProductIso p).hom c) := by
  induction c using π₀.rec with
  | mk v => rfl

def loopedBinaryMap {X : SSet.{u}} {x : X _⦋0⦌} (f : X ⊗ X ⟶ X)
    (hf : f.app _ (x, x) = x) : loopSpace x ⊗ loopSpace x ⟶ loopSpace x :=
  (loopProductIso (X := X) (Y := X) (x, x)).inv ≫ loopMap f hf

def loopedBinaryHom {X : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌} (f : X ⊗ X ⟶ X)
    (hf : f.app _ (x, x) = x) :
    homotopyGroup x 0 × homotopyGroup x 0 →* homotopyGroup x 0 := by
  let p : (X ⊗ X) _⦋0⦌ := (x, x)
  let hprod : (X ⊗ X).KanComplex := LeanFormalizations.InfinityCosmos.kanComplex_binaryProduct X X
  letI : (X ⊗ X).KanComplex := hprod
  let e := @fundamentalGroupProduct X X inferInstance inferInstance hprod p
  exact (fundamentalGroupMap f (x := p) hf).comp e.symm.toMonoidHom

abbrev loopedBinaryOperation {X : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌} (f : X ⊗ X ⟶ X)
    (hf : f.app _ (x, x) = x) (a b : homotopyGroup x 0) :=
  loopedBinaryHom f hf (a, b)

theorem loopedBinaryOperation_components {X : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌}
    (f : X ⊗ X ⟶ X) (hf : f.app _ (x, x) = x) (a b : homotopyGroup x 0) :
    loopedBinaryOperation f hf a b =
      mapπ₀ (loopedBinaryMap f hf) ((SimplicialComponents.π₀ProdEquiv _ _).symm (a, b)) := by
  let p : (X ⊗ X) _⦋0⦌ := (x, x)
  let : (X ⊗ X).KanComplex := LeanFormalizations.InfinityCosmos.kanComplex_binaryProduct X X
  let e := fundamentalGroupProduct p
  let pe := SimplicialComponents.π₀ProdEquiv (loopSpace ((fst X X).app _ p))
    (loopSpace ((snd X X).app _ p))
  let d := pe.symm (a, b)
  let c : homotopyGroup p 0 := mapπ₀ (loopProductIso p).inv d
  have hq : mapπ₀ (loopProductIso p).hom (mapπ₀ (loopProductIso p).inv d) = d := by
    rw [← mapπ₀_comp_apply, Iso.inv_hom_id, mapπ₀_id_apply]
  have hi : e.symm (a, b) = c := by
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    exact ((pe.apply_symm_apply (a, b)).symm.trans (congrArg pe hq.symm)).trans
      (fundamentalGroupProduct_components p c).symm
  change mapπ₀ (loopMap f hf) (e.symm (a, b)) = mapπ₀ (loopedBinaryMap f hf) d
  rw [hi]
  exact (mapπ₀_comp_apply (loopProductIso p).inv (loopMap f hf) d).symm

theorem loopedBinaryOperation_interchange {X : SSet.{u}} [X.KanComplex]
    {x : X _⦋0⦌} (f : X ⊗ X ⟶ X) (hf : f.app _ (x, x) = x)
    (a b c d : homotopyGroup x 0) :
    loopedBinaryOperation f hf (a * c) (b * d) =
      loopedBinaryOperation f hf a b * loopedBinaryOperation f hf c d := by
  exact (loopedBinaryHom f hf).map_mul (a, b) (c, d)

private theorem fundamentalGroupMap_comp_apply_of_eq {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] [Z.KanComplex] (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (hf : f.app _ x = y) (hg : g.app _ y = z) (hh : h.app _ x = z)
    (eq : f ≫ g = h) (a : homotopyGroup x 0) :
    fundamentalGroupMap g hg (fundamentalGroupMap f hf a) = fundamentalGroupMap h hh a := by
  subst h
  exact DFunLike.congr_fun (fundamentalGroupMap_comp f g hf hg) a

private theorem leftAxis_basepoint {X : SSet.{u}} (x : X _⦋0⦌) :
    (leftAxis x).app _ x = (x, x) := by
  have h₀ := congrArg (fun f : X ⟶ X ↦ f.app _ x)
    (CartesianMonoidalCategory.lift_fst (𝟙 X) (SSet.const x))
  have h₁ := congrArg (fun f : X ⟶ X ↦ f.app _ x)
    (CartesianMonoidalCategory.lift_snd (𝟙 X) (SSet.const x))
  exact Prod.ext h₀ (h₁.trans (const_at_vertex x x))

private theorem rightAxis_basepoint {X : SSet.{u}} (x : X _⦋0⦌) :
    (rightAxis x).app _ x = (x, x) := by
  have h₀ := congrArg (fun f : X ⟶ X ↦ f.app _ x)
    (CartesianMonoidalCategory.lift_fst (SSet.const x) (𝟙 X))
  have h₁ := congrArg (fun f : X ⟶ X ↦ f.app _ x)
    (CartesianMonoidalCategory.lift_snd (SSet.const x) (𝟙 X))
  exact Prod.ext (h₀.trans (const_at_vertex x x)) h₁

private theorem fundamentalGroupProduct_axis {X : SSet.{u}} [X.KanComplex]
    [hprod : (X ⊗ X).KanComplex] (x : X _⦋0⦌)
    (k : X ⟶ X ⊗ X) (hk : k.app _ x = (x, x)) (l r : X ⟶ X)
    (hl : k ≫ fst X X = l) (hr : k ≫ snd X X = r)
    (hpl : l.app _ x = x) (hpr : r.app _ x = x) (a : homotopyGroup x 0) :
    let p : (X ⊗ X) _⦋0⦌ := (x, x)
    let e : homotopyGroup p 0 ≃* homotopyGroup x 0 × homotopyGroup x 0 :=
      @fundamentalGroupProduct X X inferInstance inferInstance hprod p
    e (fundamentalGroupMap k (y := p) hk a) =
      (fundamentalGroupMap l hpl a, fundamentalGroupMap r hpr a) := by
  dsimp only
  apply Prod.ext
  · exact fundamentalGroupMap_comp_apply_of_eq k (fst X X) l hk rfl hpl hl a
  · exact fundamentalGroupMap_comp_apply_of_eq k (snd X X) r hk rfl hpr hr a

theorem loopedBinaryOperation_mul_one {X : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌}
    (f : X ⊗ X ⟶ X) (hf : f.app _ (x, x) = x) (hf₁ : leftAxis x ≫ f = 𝟙 X)
    (a : homotopyGroup x 0) : loopedBinaryOperation f hf a 1 = a := by
  let p : (X ⊗ X) _⦋0⦌ := (x, x)
  let : (X ⊗ X).KanComplex := LeanFormalizations.InfinityCosmos.kanComplex_binaryProduct X X
  let e := fundamentalGroupProduct p
  let g : homotopyGroup p 0 := fundamentalGroupMap (leftAxis x) (leftAxis_basepoint x) a
  have hg : e g = (a, 1) := by
    have h := fundamentalGroupProduct_axis x (leftAxis x) (leftAxis_basepoint x)
      (𝟙 X) (SSet.const x) (lift_fst _ _) (lift_snd _ _) rfl (const_at_vertex x x) a
    rw [fundamentalGroupMap_id, MonoidHom.id_apply, fundamentalGroupMap_const] at h
    exact h
  have he : e.symm (a, 1) = g := (e.symm_apply_eq).2 hg.symm
  change fundamentalGroupMap f hf (e.symm (a, 1)) = a
  rw [he]
  exact (fundamentalGroupMap_comp_apply_of_eq (leftAxis x) f (𝟙 X)
    (leftAxis_basepoint x) hf rfl hf₁ a).trans (by rw [fundamentalGroupMap_id, MonoidHom.id_apply])

theorem loopedBinaryOperation_one_mul {X : SSet.{u}} [X.KanComplex] {x : X _⦋0⦌}
    (f : X ⊗ X ⟶ X) (hf : f.app _ (x, x) = x) (hf₁ : rightAxis x ≫ f = 𝟙 X)
    (a : homotopyGroup x 0) : loopedBinaryOperation f hf 1 a = a := by
  let p : (X ⊗ X) _⦋0⦌ := (x, x)
  let : (X ⊗ X).KanComplex := LeanFormalizations.InfinityCosmos.kanComplex_binaryProduct X X
  let e := fundamentalGroupProduct p
  let g : homotopyGroup p 0 := fundamentalGroupMap (rightAxis x) (rightAxis_basepoint x) a
  have hg : e g = (1, a) := by
    have h := fundamentalGroupProduct_axis x (rightAxis x) (rightAxis_basepoint x)
      (SSet.const x) (𝟙 X) (lift_fst _ _) (lift_snd _ _) (const_at_vertex x x) rfl a
    rw [fundamentalGroupMap_const, fundamentalGroupMap_id, MonoidHom.id_apply] at h
    exact h
  have he : e.symm (1, a) = g := (e.symm_apply_eq).2 hg.symm
  change fundamentalGroupMap f hf (e.symm (1, a)) = a
  rw [he]
  exact (fundamentalGroupMap_comp_apply_of_eq (rightAxis x) f (𝟙 X)
    (rightAxis_basepoint x) hf rfl hf₁ a).trans (by rw [fundamentalGroupMap_id, MonoidHom.id_apply])

private theorem homotopyGroup_comm_of_based_unital {X : SSet.{u}} [X.KanComplex]
    {x : X _⦋0⦌} (f : X ⊗ X ⟶ X) (hf : f.app _ (x, x) = x)
    (hl : leftAxis x ≫ f = 𝟙 X) (hr : rightAxis x ≫ f = 𝟙 X)
    (a b : homotopyGroup x 0) : a * b = b * a := by
  let op := loopedBinaryOperation f hf
  have h : EckmannHilton.IsUnital op (1 : homotopyGroup x 0) :=
    .mk { left_id := loopedBinaryOperation_one_mul f hf hr
          right_id := loopedBinaryOperation_mul_one f hf hl }
  exact (EckmannHilton.mul_comm h EckmannHilton.MulOneClass.isUnital
    (fun a b c d ↦ loopedBinaryOperation_interchange f hf a c b d)).comm a b

/-- On components, every fixed-vertex binary spine composition is the given group multiplication. -/
theorem binaryLoopComposition_components {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌)
    (s : SpineSection 0 (repeatedSpineVertices x)) (a b : homotopyGroup x 0) :
    mapπ₀ (binaryLoopComposition x s) ((SimplicialComponents.π₀ProdEquiv _ _).symm (a, b)) =
      a * b := by
  let Y := loopSpace x
  let z : π₀ (Y ⊗ Y) := (SimplicialComponents.π₀ProdEquiv Y Y).symm (a, b)
  let c := mapπ₀ (spinePairIso x).inv z
  have hpair : (mapπ₀ (fst Y Y) z, mapπ₀ (snd Y Y) z) = (a, b) :=
    (SimplicialComponents.π₀ProdEquiv Y Y).apply_symm_apply (a, b)
  have hproj (i : Fin 2) :
      spineComponentsEquiv 0 (repeatedSpineVertices x) c i =
        cylinderMappingFiberComponentsEquiv x x (mapπ₀ (if i = 0 then fst Y Y else snd Y Y) z) := by
    refine (spineComponentsEquiv_apply 0 (repeatedSpineVertices x) c i).trans ?_
    apply congrArg (cylinderMappingFiberComponentsEquiv x x)
    exact (mapπ₀_comp_apply (spinePairIso x).inv (Pi.π (spineFactors (repeatedSpineVertices x)) i) z).symm.trans
      (congrArg (fun f : Y ⊗ Y ⟶ Y ↦ mapπ₀ f z) (spinePairIso_inv_π x i))
  have h₀ : spineComponentsEquiv 0 (repeatedSpineVertices x) c 0 = homotopyGroupEquiv x 0 a := by
    rw [hproj, ite_eq_left rfl]
    exact congrArg (cylinderMappingFiberComponentsEquiv x x) (congrArg Prod.fst hpair)
  have h₁ : spineComponentsEquiv 0 (repeatedSpineVertices x) c 1 = homotopyGroupEquiv x 0 b := by
    rw [hproj, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact congrArg (cylinderMappingFiberComponentsEquiv x x) (congrArg Prod.snd hpair)
  apply (homotopyGroupEquiv x 0).injective
  change homotopyGroupEquiv x 0 (mapπ₀ (binaryLoopComposition x s) z) = _
  let D : ComposableArrows X.HomotopyCategory 2 := ComposableArrows.mkOfObjOfMapSucc
    (fun _ ↦ HomotopyCategory.mk x) (spineComponentsEquiv 0 (repeatedSpineVertices x) c)
  have hcomp : homotopyGroupEquiv x 0
      (mapπ₀ (compositionOfSection 0 (repeatedSpineVertices x) s) c) = D.map' 0 2 :=
    compositionOfSection_components 0 (repeatedSpineVertices x) s c
  have hD : D.map' 0 2 = homotopyGroupEquiv x 0 a ≫ homotopyGroupEquiv x 0 b := by
    dsimp only [D]
    rw [ComposableArrows.map'_comp _ 0 1 2, ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ 0,
      ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ 1]
    exact congrArg₂ (fun g h : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x ↦ g ≫ h) h₀ h₁
  exact (congrArg (homotopyGroupEquiv x 0) (mapπ₀_comp_apply (spinePairIso x).inv _ z)).trans
    (hcomp.trans (hD.trans (homotopyGroupEquiv_mul x 0 a b).symm))

private theorem secondHomotopyGroup_mul_comm {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌)
    (a b : homotopyGroup x 1) : a * b = b * a := by
  let Y := loopSpace x
  let y := loopBasepoint x
  let : Y.KanComplex := loopSpace_kan x
  obtain ⟨s, hl, hr⟩ := exists_unital_binaryLoopComposition x
  let f := binaryLoopComposition x s
  have hf : f.app _ (y, y) = y := by
    have h := congrArg (fun g : Y ⟶ Y ↦ g.app _ y) hl
    change f.app _ ((leftAxis y).app _ y) = y at h
    rwa [leftAxis_basepoint] at h
  let a' : homotopyGroup y 0 := a
  let b' : homotopyGroup y 0 := b
  have h := homotopyGroup_comm_of_based_unital f hf hl hr a' b'
  have he := congrArg (homotopyGroupEquiv y 0) h
  rw [homotopyGroupEquiv_mul y 0 a' b', homotopyGroupEquiv_mul y 0 b' a'] at he
  apply (homotopyGroupEquiv x 1).injective
  rw [homotopyGroupEquiv_mul x 1 a b, homotopyGroupEquiv_mul x 1 b a]
  exact he

/-- Cisinski Proposition 3.8.2. The original multiplication in degree `n + 2` commutes. -/
theorem homotopyGroup_mul_comm {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌)
    (n : ℕ) (a b : homotopyGroup x (n + 1)) : a * b = b * a := by
  let Y := iteratedLoop x n
  let : Y.1.KanComplex := iteratedLoop_kan x n
  let a' : homotopyGroup Y.2 1 := a
  let b' : homotopyGroup Y.2 1 := b
  have h := congrArg (homotopyGroupEquiv Y.2 1) (secondHomotopyGroup_mul_comm Y.2 a' b')
  rw [homotopyGroupEquiv_mul Y.2 1 a' b', homotopyGroupEquiv_mul Y.2 1 b' a'] at h
  apply (homotopyGroupEquiv x (n + 1)).injective
  rw [homotopyGroupEquiv_mul x (n + 1) a b, homotopyGroupEquiv_mul x (n + 1) b a]
  exact h

/-- The degree formulation of Cisinski Proposition 3.8.2, using the §3.8.1 indexing. -/
theorem homotopyGroup_mul_comm_of_two_le {X : SSet.{u}} [X.KanComplex] (x : X _⦋0⦌)
    (k : ℕ) (hk : 2 ≤ k) : ∀ a b : homotopyGroup x (k - 1), a * b = b * a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + n - 1 = n + 1 by omega]
  exact homotopyGroup_mul_comm x n

end

end LeanFormalizations.Quasicategories.SimplicialLoopSpaces
