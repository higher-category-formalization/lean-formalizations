module

import Mathlib.CategoryTheory.Category.Cat.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-! Exact original four branches of RV A.1.4; direct scoped stock receivers.
The private testing wrappers are not new library declarations or ledger names. -/

open CategoryTheory Opposite MonoidalCategory CategoryTheory.MonoidalClosed
open scoped CategoryTheory.Prod Simplicial

universe u
noncomputable section
namespace HcfRVA14Stock

-- (i): the chosen tensor-by-X adjunction is represented by actual ordinary Hom.
#synth CartesianMonoidalCategory (Type u)
#synth MonoidalClosed (Type u)
#check Types.tensorProductAdjunction
#check MonoidalClosed.homEquiv_apply_eq
example (X Y Z : Type u) : (X ⊗ Y ⟶ Z) ≃ (Y ⟶ (coyoneda.obj (op X)).obj Z) :=
  (Types.tensorProductAdjunction X).homEquiv Y Z

private def sample : Bool ⊗ Fin 3 ⟶ Nat :=
  ↾fun p => if p.1 then p.2.val + 10 else p.2.val

private theorem type_uncurry_moving :
    MonoidalClosed.uncurry (MonoidalClosed.curry sample) = sample :=
  uncurry_curry _

private theorem type_distinct_values :
    (TypeCat.Hom.hom (X := Bool) (Y := Nat)
      ((MonoidalClosed.curry sample : Fin 3 ⟶ (Bool ⟶ Nat)) (2 : Fin 3))).toFun true = 12 ∧
    (TypeCat.Hom.hom (X := Bool) (Y := Nat)
      ((MonoidalClosed.curry sample : Fin 3 ⟶ (Bool ⟶ Nat)) (2 : Fin 3))).toFun false = 2 := by
  constructor <;> rfl

-- (ii): the actual chosen exponential of Cat and two currying orientations.
#synth CartesianMonoidalCategory Cat.{u,u}
#synth MonoidalClosed Cat.{u,u}
#check Cat.ihom_obj
#check Cat.ihom_map
#check CategoryTheory.curryingIso
#check CategoryTheory.flippingIso
#check Functor.curryingEquiv
#check Functor.curryingFlipEquiv
#check ComposableArrows.arrowEquiv
#check ComposableArrows.mk₁_hom

section CatBranch
variable {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]

example : (ihom (Cat.of A)).obj (Cat.of C) = Cat.of (A ⥤ C) :=
  Cat.ihom_obj A C

example (F : B ⥤ C) :
    (ihom (Cat.of A)).map F.toCatHom =
      ((Functor.whiskeringRight _ _ _).obj F).toCatHom :=
  Cat.ihom_map A F

example : (A ⥤ B ⥤ C) ≃ (A × B ⥤ C) := Functor.curryingEquiv
example : (B ⥤ A ⥤ C) ≃ (A × B ⥤ C) := Functor.curryingFlipEquiv

private def directedHomotopy (F G : A ⥤ C) (α : F ⟶ G) : A × Fin 2 ⥤ C :=
  Functor.curryingFlipEquiv (ComposableArrows.mk₁ α)

private theorem directed_endpoint_zero (F G : A ⥤ C) (α : F ⟶ G) (a : A) :
    (directedHomotopy F G α).obj (a, (0 : Fin 2)) = F.obj a := rfl

private theorem directed_endpoint_one (F G : A ⥤ C) (α : F ⟶ G) (a : A) :
    (directedHomotopy F G α).obj (a, (1 : Fin 2)) = G.obj a := rfl

private theorem directed_edge (F G : A ⥤ C) (α : F ⟶ G) (a : A) :
    (directedHomotopy F G α).map
      ((𝟙 a) ×ₘ (homOfLE (by decide : (0 : Fin 2) ≤ 1))) = α.app a := by
  change F.map (𝟙 a) ≫ α.app a = α.app a
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem directed_roundtrip (F G : A ⥤ C) (α : F ⟶ G) :
    (Functor.curryingFlipEquiv.symm (directedHomotopy F G α)) =
      ComposableArrows.mk₁ α :=
  Functor.curryingFlipEquiv.symm_apply_apply _

end CatBranch

-- (iii): the actual presheaf exponential at c identified through Yoneda and
-- the actual chosen tensor adjunction. The next law proves the original
-- restriction is precomposition by the represented arrow, not by an
-- arbitrary bijection or a pointwise exponential.
section Presheaves
variable {D : Type u} [SmallCategory D]

example : CartesianMonoidalCategory (Dᵒᵖ ⥤ Type u) := inferInstance
example : MonoidalClosed (Dᵒᵖ ⥤ Type u) := inferInstance
#check FunctorToTypes.monoidalClosed
#check FunctorToTypes.adj
#check Functor.functorHom
#check yonedaEquiv_symm_naturality_left
#check uncurry_natural_left

private def exponentialAt (F G : (Dᵒᵖ ⥤ Type u)) (c : D) :
    ((ihom F).obj G).obj (op c) ≃ (F ⊗ yoneda.obj c ⟶ G) :=
  yonedaEquiv.symm.trans ((ihom.adjunction F).homEquiv (yoneda.obj c) G).symm

private theorem exponentialAt_restrict (F G : (Dᵒᵖ ⥤ Type u)) {c c' : D} (f : c ⟶ c')
    (x : ((ihom F).obj G).obj (op c')) :
    exponentialAt F G c (((ihom F).obj G).map f.op x) =
      (F ◁ yoneda.map f) ≫ exponentialAt F G c' x := by
  change MonoidalClosed.uncurry (yonedaEquiv.symm (((ihom F).obj G).map f.op x)) =
    (F ◁ yoneda.map f) ≫ MonoidalClosed.uncurry (yonedaEquiv.symm x)
  rw [← yonedaEquiv_symm_naturality_left f ((ihom F).obj G) x, uncurry_natural_left]

example (F G H : (Dᵒᵖ ⥤ Type u)) :
    (F ⊗ H ⟶ G) ≃ (H ⟶ (ihom F).obj G) :=
  (ihom.adjunction F).homEquiv H G

end Presheaves

-- (iv): literal simplicial presheaf specialization.
#synth CartesianMonoidalCategory SSet.{u}
#synth MonoidalClosed SSet.{u}
example (F G H : SSet.{u}) :
    (F ⊗ H ⟶ G) ≃ (H ⟶ (ihom F).obj G) :=
  (ihom.adjunction F).homEquiv H G

#print axioms Types.tensorProductAdjunction
#print axioms type_uncurry_moving
#print axioms type_distinct_values
#print axioms Cat.cartesianClosed
#print axioms Cat.ihom_obj
#print axioms Cat.ihom_map
#print axioms CategoryTheory.curryingIso
#print axioms CategoryTheory.flippingIso
#print axioms Functor.curryingEquiv
#print axioms Functor.curryingFlipEquiv
#print axioms ComposableArrows.arrowEquiv
#print axioms directed_endpoint_zero
#print axioms directed_endpoint_one
#print axioms directed_edge
#print axioms directed_roundtrip
#print axioms FunctorToTypes.monoidalClosed
#print axioms FunctorToTypes.adj
#print axioms exponentialAt
#print axioms exponentialAt_restrict

end HcfRVA14Stock
