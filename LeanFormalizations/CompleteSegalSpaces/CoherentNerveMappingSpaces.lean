module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveExternalProduct
public import LeanFormalizations.CompleteSegalSpaces.Reedy

import LeanFormalizations.CompleteSegalSpaces.VerticalSimplexMates
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Mapping spaces into the coherent nerve

Simplicial spaces are cartesian closed by their equivalence with presheaves
on the product of the simplex categories. The horizontal simplicial hom out
of a space is the zero row of its internal hom. For a space of the form
`B □ Δ[n]`, the horizontal hom into a coherent nerve agrees with the
simplicial hom out of its realization. This is the calculation on external
products in Riehl–Verity, *Elements of ∞-Category Theory*, E.2.2(ii).

For any simplicial space, taking a horizontal weighted limit of a vertically
discrete cotensor multiplies the two weights. This relates the ambient
cotensor of E.1.3(i) to the restriction maps for complete Segal spaces.
-/

public section

open CategoryTheory Functor MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The pointwise cartesian structure on simplicial spaces is closed. -/
noncomputable instance simplicialSpaceMonoidalClosed : MonoidalClosed (SimplicialObject SSet.{u}) :=
  cartesianClosedOfEquiv bisimplicialPresheafEquivalence.{u}.symm

private def externalProductDegreeIso (K B : SSet.{u}) (m d : SimplexCategoryᵒᵖ) (n : ℕ) :
    (((externalStandardSimplex n).obj (K ⊗ B)).obj m).obj d ≅
      (((verticallyDiscrete.obj K) ⊗ (externalStandardSimplex n).obj B).obj m).obj d :=
  (Equiv.prodAssoc _ _ _).toIso

private def externalProductLevelIso (K B : SSet.{u}) (m : SimplexCategoryᵒᵖ) (n : ℕ) :
    ((externalStandardSimplex n).obj (K ⊗ B)).obj m ≅
      ((verticallyDiscrete.obj K) ⊗ (externalStandardSimplex n).obj B).obj m :=
  NatIso.ofComponents (fun d ↦ externalProductDegreeIso K B m d n) (fun θ ↦ by
    apply ConcreteCategory.hom_ext
    intro x
    rfl)

private def externalProductObjectIso (K B : SSet.{u}) (n : ℕ) :
    (externalStandardSimplex n).obj (K ⊗ B) ≅
      (verticallyDiscrete.obj K) ⊗ (externalStandardSimplex n).obj B :=
  NatIso.ofComponents (fun m ↦ externalProductLevelIso K B m n) (fun θ ↦ by
    ext d x
    rfl)

private def externalProductTensorIso (B : SSet.{u}) (n : ℕ) :
    tensorRight B ⋙ externalStandardSimplex n ≅
      verticallyDiscrete ⋙ tensorRight ((externalStandardSimplex n).obj B) :=
  NatIso.ofComponents (fun K ↦ externalProductObjectIso K B n) (fun f ↦ by
    ext m d x
    rfl)

private noncomputable def realizationTensorLeftIso (n : ℕ) (B : SSet.{u}) :
    (verticallyDiscrete ⋙ tensorLeft ((externalStandardSimplex n).obj B)) ⋙
      coherentNerveRealization ≅
    tensorLeft (coherentNerveRealization.obj ((externalStandardSimplex n).obj B)) :=
  let K := ordinalGroupoidNerve.{u}.obj ⦋n⦌
  let X := (externalStandardSimplex n).obj B
  let realizationIso := coherentNerveRealizationExternalStandardSimplexIso n
  isoWhiskerRight (isoWhiskerLeft verticallyDiscrete (BraidedCategory.tensorLeftIsoTensorRight X))
      coherentNerveRealization ≪≫
    isoWhiskerRight (externalProductTensorIso B n).symm coherentNerveRealization ≪≫
    Functor.associator (tensorRight B) (externalStandardSimplex n) coherentNerveRealization ≪≫
    isoWhiskerLeft (tensorRight B) realizationIso ≪≫
    (tensorRightTensor B K).symm ≪≫
    (BraidedCategory.tensorLeftIsoTensorRight (B ⊗ K)).symm ≪≫
    (curriedTensor SSet).mapIso (realizationIso.app B).symm

/-- For an external product with a vertical standard simplex, the zero row of
the internal hom into a coherent nerve is the simplicial internal hom out of
the realization of that external product. -/
noncomputable def coherentNerveMappingSpaceExternalStandardSimplexIso (n : ℕ) (B : SSet.{u}) :
    coherentNerve ⋙ ihom ((externalStandardSimplex n).obj B) ⋙ rowZero ≅
      ihom (coherentNerveRealization.obj ((externalStandardSimplex n).obj B)) :=
  let X := (externalStandardSimplex n).obj B
  let adj := (verticallyDiscreteAdjRowZero.comp (ihom.adjunction X)).comp coherentNerveAdjunction
  (adj.ofNatIsoLeft (realizationTensorLeftIso n B)).rightAdjointUniq
    (ihom.adjunction (coherentNerveRealization.obj X))

-- Take the external product of walking arrows as source and the coherent nerve
-- of the walking arrow as target.
noncomputable example :
    let X := (externalStandardSimplex.{0} 1).obj Δ[1]
    rowZero.obj ((ihom X).obj (coherentNerve.obj Δ[1])) ≅
      (ihom (coherentNerveRealization.obj X)).obj Δ[1] :=
  (coherentNerveMappingSpaceExternalStandardSimplexIso 1 (Δ[1] : SSet.{0})).app Δ[1]

set_option backward.isDefEq.respectTransparency false in
private theorem verticalSimplexAdjunction_homEquiv_map {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌)
    {L : SSet.{u}} {X : SimplicialObject SSet.{u}} (f : (externalStandardSimplex k).obj L ⟶ X) :
    (verticalSimplexAdjunction k).homEquiv L X f ≫ (horizontalColumnFunctors.map θ.op).app X =
      (verticalSimplexAdjunction n).homEquiv L X
        ((externalStandardSimplexFunctors.map θ).app L ≫ f) := by
  let a := verticalSimplexAdjunction.{u} k
  let b := verticalSimplexAdjunction.{u} n
  let e := externalStandardSimplexFunctors.{u}.map θ
  let g := horizontalColumnFunctors.{u}.map θ.op
  let f' := a.homEquiv L X f
  have h := conjugateEquiv_counit a b e X
  rw [externalStandardSimplexFunctors_map_mate θ] at h
  change f' ≫ g.app X = b.homEquiv L X (e.app L ≫ f)
  apply (b.homEquiv L X).symm.injective
  rw [Equiv.symm_apply_apply]
  calc
    (b.homEquiv L X).symm (f' ≫ g.app X) =
        (externalStandardSimplex n).map f' ≫
          (externalStandardSimplex n).map (g.app X) ≫ b.counit.app X := by
      rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
    _ = (externalStandardSimplex n).map f' ≫ e.app _ ≫ a.counit.app X := by
      rw [h]
    _ = e.app L ≫ (externalStandardSimplex k).map f' ≫ a.counit.app X := by
      exact Eq.trans (Category.assoc _ _ _).symm
        (Eq.trans (congrArg (fun j => j ≫ a.counit.app X) (e.naturality f'))
          (Category.assoc _ _ _))
    _ = e.app L ≫ f := by
      exact congrArg (e.app L ≫ ·)
        ((a.homEquiv_counit (g := f')).symm.trans ((a.homEquiv L X).symm_apply_apply f))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def horizontalCotensorWeightEquiv (K L : SSet.{u})
    (X : SimplicialObject SSet.{u}) (n : ℕ) :
    (L ⟶ horizontalColumn ((ihom (verticallyDiscrete.obj K)).obj X) (op ⦋n⦌)) ≃
      (K ⊗ L ⟶ horizontalColumn X (op ⦋n⦌)) :=
  ((verticalSimplexAdjunction n).homEquiv L _).symm.trans
    (((ihom.adjunction (verticallyDiscrete.obj K)).homEquiv _ X).symm.trans
      (((externalProductObjectIso K L n).symm.homCongr (Iso.refl X)).trans
        ((verticalSimplexAdjunction n).homEquiv (K ⊗ L) X)))

set_option backward.isDefEq.respectTransparency false in
private theorem externalProductObjectIso_hom_vertical (K L : SSet.{u})
    {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌) :
    (externalStandardSimplexFunctors.map θ).app (K ⊗ L) ≫ (externalProductObjectIso K L k).hom =
      (externalProductObjectIso K L n).hom ≫
        (verticallyDiscrete.obj K ◁ (externalStandardSimplexFunctors.map θ).app L) := by
  apply NatTrans.ext
  funext m
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem externalProductObjectIso_hom_weight (K : SSet.{u}) {L M : SSet.{u}}
    (i : L ⟶ M) (n : ℕ) :
    (externalStandardSimplex n).map (K ◁ i) ≫ (externalProductObjectIso K M n).hom =
      (externalProductObjectIso K L n).hom ≫
        (verticallyDiscrete.obj K ◁ (externalStandardSimplex n).map i) := by
  apply NatTrans.ext
  funext m
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem horizontalCotensorWeightEquiv_vertical (K L : SSet.{u})
    (X : SimplicialObject SSet.{u}) {n k : ℕ} (θ : ⦋n⦌ ⟶ ⦋k⦌)
    (f : L ⟶ horizontalColumn ((ihom (verticallyDiscrete.obj K)).obj X) (op ⦋k⦌)) :
    horizontalCotensorWeightEquiv K L X n
        (f ≫ (horizontalColumnFunctors.map θ.op).app ((ihom (verticallyDiscrete.obj K)).obj X)) =
      horizontalCotensorWeightEquiv K L X k f ≫ (horizontalColumnFunctors.map θ.op).app X := by
  let Y := (ihom (verticallyDiscrete.obj K)).obj X
  let e := externalStandardSimplexFunctors.{u}.map θ
  let a := verticalSimplexAdjunction.{u} n
  let b := verticalSimplexAdjunction.{u} k
  let c := ihom.adjunction (verticallyDiscrete.obj K)
  let p := (b.homEquiv L Y).symm f
  have hp : (a.homEquiv L Y).symm (f ≫ (horizontalColumnFunctors.map θ.op).app Y) =
      e.app L ≫ p := by
    apply (a.homEquiv L Y).injective
    erw [Equiv.apply_symm_apply, ← verticalSimplexAdjunction_homEquiv_map θ,
      Equiv.apply_symm_apply]
  simp only [horizontalCotensorWeightEquiv, Equiv.trans_apply]
  erw [hp, c.homEquiv_naturality_left_symm, verticalSimplexAdjunction_homEquiv_map θ]
  apply congrArg (a.homEquiv (K ⊗ L) X)
  let q := (c.homEquiv ((externalStandardSimplex k).obj L) X).symm p
  change (externalProductObjectIso K L n).hom ≫ (verticallyDiscrete.obj K ◁ e.app L) ≫ q ≫ 𝟙 X =
    e.app (K ⊗ L) ≫ (externalProductObjectIso K L k).hom ≫ q ≫ 𝟙 X
  rw [← Category.assoc, ← externalProductObjectIso_hom_vertical K L θ, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem horizontalCotensorWeightEquiv_weight (K : SSet.{u}) {L M : SSet.{u}}
    (i : L ⟶ M) (X : SimplicialObject SSet.{u}) (n : ℕ)
    (f : M ⟶ horizontalColumn ((ihom (verticallyDiscrete.obj K)).obj X) (op ⦋n⦌)) :
    horizontalCotensorWeightEquiv K L X n (i ≫ f) =
      (K ◁ i) ≫ horizontalCotensorWeightEquiv K M X n f := by
  let a := verticalSimplexAdjunction.{u} n
  let c := ihom.adjunction (verticallyDiscrete.obj K)
  simp only [horizontalCotensorWeightEquiv, Equiv.trans_apply]
  erw [a.homEquiv_naturality_left_symm, c.homEquiv_naturality_left_symm,
    ← a.homEquiv_naturality_left (K ◁ i)]
  apply congrArg (a.homEquiv (K ⊗ L) X)
  let q := (c.homEquiv ((externalStandardSimplex n).obj M) X).symm ((a.homEquiv M _).symm f)
  change (externalProductObjectIso K L n).hom ≫
      (verticallyDiscrete.obj K ◁ (externalStandardSimplex n).map i) ≫ q ≫ 𝟙 X =
    (externalStandardSimplex n).map (K ◁ i) ≫ (externalProductObjectIso K M n).hom ≫ q ≫ 𝟙 X
  rw [← Category.assoc, ← externalProductObjectIso_hom_weight K i n, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Taking the horizontal limit of a vertically discrete cotensor is equivalent
to weighting the original simplicial space by the product of the two weights.
This is the ambient cotensor calculation for Riehl–Verity E.1.3(i) and E.2.2. -/
noncomputable def horizontalWeightedLimitCotensorIso (K L : SSet.{u})
    (X : SimplicialObject SSet.{u}) :
    horizontalWeightedLimit ((ihom (verticallyDiscrete.obj K)).obj X) L ≅
      horizontalWeightedLimit X (K ⊗ L) :=
  NatIso.ofComponents (fun n ↦ (horizontalCotensorWeightEquiv K L X n.unop.len).toIso)
    (fun {n k} θ ↦ by
      apply ConcreteCategory.hom_ext
      intro f
      exact horizontalCotensorWeightEquiv_vertical K L X θ.unop f)

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal restriction after cotensoring corresponds to restriction along
the product of the weight map with the identity of the cotensor weight. -/
theorem horizontalWeightedLimitCotensorIso_restriction (K : SSet.{u}) {L M : SSet.{u}}
    (i : L ⟶ M) (X : SimplicialObject SSet.{u}) :
    horizontalRestriction ((ihom (verticallyDiscrete.obj K)).obj X) i ≫
        (horizontalWeightedLimitCotensorIso K L X).hom =
      (horizontalWeightedLimitCotensorIso K M X).hom ≫ horizontalRestriction X (K ◁ i) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro f
  exact horizontalCotensorWeightEquiv_weight K i X n.unop.len f

-- In vertical degree one, restriction along the two horizontal vertices of
-- the walking-arrow weight gives different results for the same family.
set_option backward.isDefEq.respectTransparency false in
noncomputable example :
    let K := (Δ[1] : SSet.{0})
    let V := (Δ[0] : SSet.{0})
    let X := (externalStandardSimplex 1).obj (K ⊗ K)
    let Y := (ihom (verticallyDiscrete.obj K)).obj X
    let d := op ⦋1⦌
    let a : K ⊗ K ⟶ horizontalColumn X d :=
      { app m := ↾fun v => (v, SSet.yonedaEquiv (𝟙 K))
        naturality := by
          intro m n θ
          apply ConcreteCategory.hom_ext
          intro v
          rfl }
    let f := (horizontalWeightedLimitCotensorIso K K X).inv.app d a
    let i (j : Fin 2) : V ⟶ K := SSet.stdSimplex.map (SimplexCategory.δ j)
    (horizontalRestriction Y (i 0)).app d f ≠ (horizontalRestriction Y (i 1)).app d f := by
  intro K V X Y d a f i h
  have recovered (j : Fin 2) :
      (horizontalWeightedLimitCotensorIso K V X).hom.app d
          ((horizontalRestriction Y (i j)).app d f) = (K ◁ i j) ≫ a := by
    let e := horizontalWeightedLimitCotensorIso K K X
    have hd := congrArg (fun g : horizontalWeightedLimit Y K ⟶
        horizontalWeightedLimit X (K ⊗ V) => g.app d)
      (horizontalWeightedLimitCotensorIso_restriction K (i j) X)
    have hi := ConcreteCategory.congr_hom hd f
    have he₀ := congrArg (fun g : horizontalWeightedLimit X (K ⊗ K) ⟶
        horizontalWeightedLimit X (K ⊗ K) => g.app d) e.inv_hom_id
    have he := ConcreteCategory.congr_hom he₀
      (show (horizontalWeightedLimit X (K ⊗ K)).obj d from a)
    change (e.hom.app d) f = a at he
    change _ = (K ◁ i j) ≫ (e.hom.app d) f at hi
    rw [he] at hi
    exact hi
  have h' : (K ◁ i 0) ≫ a = (K ◁ i 1) ≫ a :=
    (recovered 0).symm.trans ((congrArg _ h).trans (recovered 1))
  let idVertex : V.obj (op ⦋0⦌) := SSet.yonedaEquiv (𝟙 V)
  let k : K.obj (op ⦋0⦌) := SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 2))
  have hx₀ := congrArg (fun g : K ⊗ V ⟶ horizontalColumn X d => g.app (op ⦋0⦌)) h'
  let x : (K ⊗ V).obj (op ⦋0⦌) := (k, idVertex)
  have hx := ConcreteCategory.congr_hom hx₀ x
  have hi := congrArg (fun x : (K.obj (op ⦋0⦌) × K.obj (op ⦋0⦌)) × K.obj d => x.1.2) hx
  change (i 0).app (op ⦋0⦌) idVertex = (i 1).app (op ⦋0⦌) idVertex at hi
  have hδ (j : Fin 2) : (i j).app (op ⦋0⦌) idVertex =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j) := by
    rw [← SSet.yonedaEquiv_map, ← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [hδ, hδ] at hi
  have hf := SSet.stdSimplex.objEquiv.symm.injective hi
  have hv := congrArg (fun g : ⦋0⦌ ⟶ ⦋1⦌ => g.toOrderHom (0 : Fin 1)) hf
  exact (by decide : (1 : Fin 2) ≠ 0) hv

end LeanFormalizations.CompleteSegalSpaces
