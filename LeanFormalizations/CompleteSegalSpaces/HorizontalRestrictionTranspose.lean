module

public import LeanFormalizations.CompleteSegalSpaces.Reedy
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality

/-!
# Transposition of horizontal weighted restrictions

Exchanging the two axes of a bisimplicial set interchanges the two
weights in the Hom into its horizontal weighted limit. The equivalence
transposes the actual lifting tests used in Riehl–Verity,
*Elements of ∞-Category Theory*, C.5.5 and E.2.1.
-/

public section

open CategoryTheory Functor Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- Exchange the horizontal and vertical axes of a simplicial space. -/
abbrev transposeSimplicialSpace (X : SimplicialObject SSet.{u}) :
    SimplicialObject SSet.{u} :=
  horizontalColumnFunctors.flip.obj X

set_option backward.isDefEq.respectTransparency false in
private def transposeHorizontalWeightedMap (X : SimplicialObject SSet.{u})
    {K B : SSet.{u}} (f : B ⟶ horizontalWeightedLimit X K) :
    K ⟶ horizontalWeightedLimit (transposeSimplicialSpace X) B where
  app m := ↾fun a =>
    { app n := ↾fun b => ((f.app n) b).app m a
      naturality n n' θ := by
        apply ConcreteCategory.hom_ext
        intro b
        have hn := ConcreteCategory.congr_hom (f.naturality θ) b
        exact ConcreteCategory.congr_hom
          (congrArg (fun g : K ⟶ horizontalColumn X n' => g.app m) hn) a }
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro a
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro b
    exact ConcreteCategory.congr_hom (((f.app n) b).naturality θ) a

set_option backward.isDefEq.respectTransparency false in
/-- A map into a horizontal weighted limit is equivalently a map with the
two weights exchanged into the horizontal weighted limit of the transpose. -/
def horizontalWeightedMapTranspose (X : SimplicialObject SSet.{u}) (K B : SSet.{u}) :
    (B ⟶ horizontalWeightedLimit X K) ≃
      (K ⟶ horizontalWeightedLimit (transposeSimplicialSpace X) B) where
  toFun := transposeHorizontalWeightedMap X
  invFun := transposeHorizontalWeightedMap (transposeSimplicialSpace X)
  left_inv f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro b
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  right_inv f := by
    apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro a
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro b
    rfl

/-- Evaluation of the transposed family interchanges the two simplex inputs. -/
theorem horizontalWeightedMapTranspose_app_apply (X : SimplicialObject SSet.{u})
    {K B : SSet.{u}} (f : B ⟶ horizontalWeightedLimit X K)
    (m n : SimplexCategoryᵒᵖ) (a : K.obj m) (b : B.obj n) :
    (((horizontalWeightedMapTranspose X K B f).app m) a).app n b =
      ((f.app n) b).app m a := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a horizontal weight transposes to precomposition. -/
theorem horizontalWeightedMapTranspose_restrict (X : SimplicialObject SSet.{u})
    {K L B : SSet.{u}} (i : K ⟶ L) (f : B ⟶ horizontalWeightedLimit X L) :
    horizontalWeightedMapTranspose X K B (f ≫ horizontalRestriction X i) =
      i ≫ horizontalWeightedMapTranspose X L B f := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro b
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Precomposing a family transposes to restriction of the exchanged weight. -/
theorem horizontalWeightedMapTranspose_precomp (X : SimplicialObject SSet.{u})
    {K A B : SSet.{u}} (j : A ⟶ B) (f : B ⟶ horizontalWeightedLimit X K) :
    horizontalWeightedMapTranspose X K A (j ≫ f) =
      horizontalWeightedMapTranspose X K B f ≫ horizontalRestriction (transposeSimplicialSpace X) j := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro a
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro b
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem transposeHorizontalRestriction_hasLiftingProperty (X : SimplicialObject SSet.{u})
    {K L A B : SSet.{u}} (i : K ⟶ L) (j : A ⟶ B)
    (h : HasLiftingProperty j (horizontalRestriction X i)) :
    HasLiftingProperty i (horizontalRestriction (transposeSimplicialSpace X) j) where
  sq_hasLift := by
    intro f g square
    let F := (horizontalWeightedMapTranspose X L A).symm g
    let G := (horizontalWeightedMapTranspose X K B).symm f
    have square' : CommSq F j (horizontalRestriction X i) G := by
      constructor
      apply (horizontalWeightedMapTranspose X K A).injective
      rw [horizontalWeightedMapTranspose_restrict, horizontalWeightedMapTranspose_precomp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact square.w.symm
    let _ : square'.HasLift := h.sq_hasLift square'
    refine CommSq.HasLift.mk'
      { l := horizontalWeightedMapTranspose X L B square'.lift
        fac_left := ?_
        fac_right := ?_ }
    · rw [← horizontalWeightedMapTranspose_restrict, square'.fac_right, Equiv.apply_symm_apply]
    · rw [← horizontalWeightedMapTranspose_precomp, square'.fac_left, Equiv.apply_symm_apply]

/-- A lifting problem for horizontal restriction is equivalent to the
lifting problem with the two maps exchanged after transposing the space. -/
theorem horizontalRestriction_hasLiftingProperty_iff_transpose (X : SimplicialObject SSet.{u})
    {K L A B : SSet.{u}} (i : K ⟶ L) (j : A ⟶ B) :
    HasLiftingProperty j (horizontalRestriction X i) ↔
      HasLiftingProperty i (horizontalRestriction (transposeSimplicialSpace X) j) :=
  ⟨transposeHorizontalRestriction_hasLiftingProperty X i j,
    transposeHorizontalRestriction_hasLiftingProperty (transposeSimplicialSpace X) j i⟩

-- Transpose the family of pairs of walking-arrow simplices. In bidegree
-- (1,1), replacing the identity by the constant arrow in either variable
-- changes the corresponding coordinate.
set_option backward.isDefEq.respectTransparency false in
example :
    let I := (Δ[1] : SSet.{0})
    let X := (externalStandardSimplex 1).obj I
    let f : I ⟶ horizontalWeightedLimit X I :=
      { app n := ↾fun b =>
          { app m := ↾fun a => (a, b)
            naturality _ _ _ := by rfl }
        naturality n n' θ := by
          apply ConcreteCategory.hom_ext
          intro b
          apply NatTrans.ext
          funext m
          apply ConcreteCategory.hom_ext
          intro a
          rfl }
    let d := op ⦋1⦌
    let a : I.obj d := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let b : I.obj d := SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ (0 : Fin 2))
    let t := horizontalWeightedMapTranspose X I I f
    ((t.app d) a).app d a ≠ ((t.app d) b).app d a ∧
      ((t.app d) a).app d a ≠ ((t.app d) a).app d b := by
  intro I X f d a b t
  have hab : a ≠ b := by
    intro h
    have h' := SSet.stdSimplex.objEquiv.symm.injective h
    exact (by decide : (1 : Fin 2) ≠ 0)
      (congrArg (fun q : ⦋1⦌ ⟶ ⦋1⦌ => q.toOrderHom (1 : Fin 2)) h')
  have value (x y : I.obj d) : ((t.app d) x).app d y = (x, y) :=
    horizontalWeightedMapTranspose_app_apply X f d d x y
  rw [value, value, value]
  exact ⟨fun eq => hab (congrArg Prod.fst eq), fun eq => hab (congrArg Prod.snd eq)⟩

end LeanFormalizations.CompleteSegalSpaces
