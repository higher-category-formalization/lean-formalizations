module

public import LeanFormalizations.CompleteSegalSpaces.CompleteSegalCotensor
public import LeanFormalizations.CompleteSegalSpaces.ModelEnrichedComparison
public import LeanFormalizations.CompleteSegalSpaces.RowZeroCotensor
public import LeanFormalizations.InfinityCosmos.Cotensor

import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Simplicial cotensors of complete Segal spaces

The ambient cotensor by a vertically discrete weight represents the
simplicial cotensor in the zero-row enrichment. Evaluation is the
adjunct of the ambient closed evaluation, and its actual comparison
is the closed currying isomorphism followed by the zero-row cotensor
comparison. This is the cotensor universal property in
Riehl–Verity, *Elements of ∞-Category Theory*, A.4.6, E.1.3(i), and E.2.2.
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SimplicialCategory
open CartesianMonoidalCategory (fst snd lift prodComparison)
open LeanFormalizations.InfinityCosmos
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private noncomputable def closedCotensorExchange (D X A : BisimplicialSet.{u}) :
    (ihom X).obj ((ihom D).obj A) ≅ (ihom D).obj ((ihom X).obj A) :=
  (ihomCurryIso D X A).symm ≪≫ (internalHom.mapIso (β_ X D).op).app A ≪≫ ihomCurryIso X D A

set_option backward.isDefEq.respectTransparency false in
private theorem closedCotensorExchange_uncurry (D X A : BisimplicialSet.{u}) :
    let T := (ihom D).obj A
    let S := (ihom X).obj T
    uncurry (closedCotensorExchange D X A).hom =
      (β_ D S).hom ≫ S ◁ curry ((β_ T D).hom ≫ (ihom.ev D).app A) ≫ MonoidalClosed.comp X T A := by
  intro T S
  apply uncurry_injective
  dsimp only [closedCotensorExchange]
  simp only [Iso.trans_hom, Iso.symm_hom, ihomCurryIso_hom, ihomCurryIso_inv]
  change uncurry (uncurry (ihomUncurry D X A ≫ (pre (β_ X D).hom).app A ≫ ihomCurry X D A)) = _
  simp only [uncurry_natural_left, uncurry_ihomCurry, uncurry_curry, comp_eq, compTranspose_eq]
  dsimp only [S, T]
  simp only [associator_inv_naturality_right_assoc]
  rw [← whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_pre_app, uncurry_ihomUncurry]
  let v : D ⟶ (ihom T).obj A := curry ((β_ T D).hom ≫ (ihom.ev D).app A)
  let q : X ⊗ S ⟶ T := (ihom.ev X).app T
  let r := (ihom.ev D).app A
  change (α_ X D S).inv ≫ (β_ X D).hom ▷ S ≫ (α_ D X S).hom ≫ D ◁ q ≫ r =
    X ◁ (β_ D S).hom ≫ X ◁ S ◁ v ≫ (α_ X S ((ihom T).obj A)).inv ≫
      q ▷ ((ihom T).obj A) ≫ (ihom.ev T).app A
  symm
  calc
    _ = X ◁ (β_ D S).hom ≫ (α_ X S D).inv ≫ (X ⊗ S) ◁ v ≫
        q ▷ ((ihom T).obj A) ≫ (ihom.ev T).app A := by
      exact congrArg (fun f => X ◁ (β_ D S).hom ≫ f)
        (associator_inv_naturality_right_assoc X S v _)
    _ = X ◁ (β_ D S).hom ≫ (α_ X S D).inv ≫ q ▷ D ≫ (β_ T D).hom ≫ r := by
      rw [whisker_exchange_assoc q v, ← uncurry_eq]
      exact congrArg (fun f => X ◁ (β_ D S).hom ≫ (α_ X S D).inv ≫ q ▷ D ≫ f)
        (uncurry_curry _)
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_left_assoc q, BraidedCategory.braiding_tensor_left_hom]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
        SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp]

local instance : Limits.PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

set_option backward.isDefEq.respectTransparency false in
private theorem rowZeroAdjunct_tensor {P Q : SSet.{u}} {U V : BisimplicialSet.{u}}
    (f : verticallyDiscrete.obj P ⟶ U) (g : verticallyDiscrete.obj Q ⟶ V) :
    verticallyDiscreteAdjRowZero.homEquiv (P ⊗ Q) (U ⊗ V)
        (prodComparison verticallyDiscrete P Q ≫ (f ⊗ₘ g)) =
      (verticallyDiscreteAdjRowZero.homEquiv P U f ⊗ₘ verticallyDiscreteAdjRowZero.homEquiv Q V g) ≫
        inv (prodComparison rowZero U V) := by
  open CartesianMonoidalCategory in
    have hpair : prodComparison verticallyDiscrete P Q ≫ (f ⊗ₘ g) =
        lift (verticallyDiscrete.map (fst P Q) ≫ f) (verticallyDiscrete.map (snd P Q) ≫ g) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, ← Category.assoc, prodComparison_fst, lift_fst]
      · rw [Category.assoc, tensorHom_snd, ← Category.assoc, prodComparison_snd, lift_snd]
  rw [hpair, rowZero_homEquiv_lift, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_left]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem verticallyDiscrete_prodComparison_braiding (K L : SSet.{u}) :
    prodComparison verticallyDiscrete K L ≫ (β_ (verticallyDiscrete.obj K) (verticallyDiscrete.obj L)).hom =
      verticallyDiscrete.map (β_ K L).hom ≫ prodComparison verticallyDiscrete L K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
      CartesianMonoidalCategory.prodComparison_snd, CartesianMonoidalCategory.prodComparison_fst,
      ← Functor.map_comp]
  · simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd,
      CartesianMonoidalCategory.prodComparison_fst, CartesianMonoidalCategory.prodComparison_snd,
      ← Functor.map_comp]

/-- The ambient cotensor, regarded as an object of the complete Segal space
category. -/
noncomputable def completeSegalSpaceCotensorObj (K : SSet.{u}) (A : CompleteSegalSpace.{u}) :
    CompleteSegalSpace.{u} :=
  ⟨(ihom (verticallyDiscrete.obj K)).obj A.obj,
    isCompleteSegalSpaceSpec_verticallyDiscreteCotensor A.property K⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a complete Segal cotensor, obtained from ambient evaluation
under the vertically discrete/zero-row adjunction. -/
noncomputable def completeSegalSpaceCotensorEval (K : SSet.{u}) (A : CompleteSegalSpace.{u}) :
    K ⟶ sHom (completeSegalSpaceCotensorObj K A) A :=
  let D := verticallyDiscrete.obj K
  let T := (ihom D).obj A.obj
  verticallyDiscreteAdjRowZero.homEquiv K ((ihom T).obj A.obj)
    (curry ((β_ T D).hom ≫ (ihom.ev D).app A.obj))

set_option backward.isDefEq.respectTransparency false in
private theorem completeSegalSpaceCotensorComparison_eq (K : SSet.{u})
    (A X : CompleteSegalSpace.{u}) :
    cotensorComparison (completeSegalSpaceCotensorEval K A) X =
      rowZero.map (closedCotensorExchange (verticallyDiscrete.obj K) X.obj A.obj).hom ≫
        (rowZeroVerticallyDiscreteCotensorIso K).hom.app ((ihom X.obj).obj A.obj) := by
  let D := verticallyDiscrete.obj K
  let T := (ihom D).obj A.obj
  let S := (ihom X.obj).obj T
  let Z := (ihom X.obj).obj A.obj
  let P := (ihom T).obj A.obj
  let H := rowZero.obj S
  let a := verticallyDiscreteAdjRowZero.{u}
  let v : D ⟶ P := curry ((β_ T D).hom ≫ (ihom.ev D).app A.obj)
  let r := (closedCotensorExchange D X.obj A.obj).hom
  let c := MonoidalClosed.comp X.obj T A.obj
  let w := a.homEquiv K P v
  let m := inv (prodComparison rowZero S P)
  change curry ((β_ K H).hom ≫ H ◁ w ≫ m ≫ rowZero.map c) =
    rowZero.map r ≫ (rowZeroVerticallyDiscreteCotensorIso K).hom.app Z
  apply uncurry_injective
  rw [uncurry_curry, rowZeroVerticallyDiscreteCotensorIso_uncurry]
  have hAdj : (a.homEquiv H ((ihom D).obj Z)).symm (rowZero.map r) = a.counit.app S ≫ r := by
    have h := a.homEquiv_naturality_right_symm (𝟙 H) r
    rw [Category.id_comp] at h
    rw [← a.homEquiv_symm_id S]
    exact h
  have hEval : uncurry r = (β_ D S).hom ≫ S ◁ v ≫ c :=
    closedCotensorExchange_uncurry D X.obj A.obj
  have hId : a.homEquiv H S (a.counit.app S) = 𝟙 H := by
    rw [← a.homEquiv_symm_id S, Equiv.apply_symm_apply]
  change (β_ K H).hom ≫ H ◁ w ≫ m ≫ rowZero.map c =
    a.homEquiv (K ⊗ H) Z
      (prodComparison verticallyDiscrete K H ≫
        uncurry ((a.homEquiv H ((ihom D).obj Z)).symm (rowZero.map r)))
  rw [hAdj, uncurry_natural_left, hEval]
  symm
  calc
    _ = a.homEquiv (K ⊗ H) Z
        (verticallyDiscrete.map (β_ K H).hom ≫
          ((prodComparison verticallyDiscrete H K ≫ (a.counit.app S ⊗ₘ v)) ≫ c)) := by
      apply congrArg (a.homEquiv (K ⊗ H) Z)
      change prodComparison verticallyDiscrete K H ≫ D ◁ a.counit.app S ≫
        (β_ D S).hom ≫ S ◁ v ≫ c = _
      calc
        _ = prodComparison verticallyDiscrete K H ≫ (β_ D (verticallyDiscrete.obj H)).hom ≫
            (a.counit.app S ⊗ₘ v) ≫ c := by
          have hBraid : D ◁ a.counit.app S ≫ (β_ D S).hom ≫ S ◁ v ≫ c =
              (β_ D (verticallyDiscrete.obj H)).hom ≫ a.counit.app S ▷ D ≫ S ◁ v ≫ c :=
            BraidedCategory.braiding_naturality_right_assoc D (a.counit.app S) (S ◁ v ≫ c)
          rw [hBraid, tensorHom_def_assoc]
          rfl
        _ = _ := by
          rw [← Category.assoc (prodComparison verticallyDiscrete K H),
            verticallyDiscrete_prodComparison_braiding]
          simp only [Category.assoc]
    _ = _ := by
      rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right, rowZeroAdjunct_tensor]
      change (β_ K H).hom ≫ (((a.homEquiv H S (a.counit.app S) ⊗ₘ w) ≫ m) ≫ rowZero.map c) = _
      rw [hId, id_tensorHom]
      simp only [Category.assoc]

/-- Any complete Segal space admits the actual simplicial cotensor by an
arbitrary simplicial set in the zero-row enrichment. -/
noncomputable def completeSegalSpaceSimplicialCotensor (K : SSet.{u}) (A : CompleteSegalSpace.{u}) :
    SimplicialCotensor K A where
  obj := completeSegalSpaceCotensorObj K A
  eval := completeSegalSpaceCotensorEval K A
  isIso_comparison X := by
    rw [completeSegalSpaceCotensorComparison_eq]
    let e := rowZero.mapIso (closedCotensorExchange (verticallyDiscrete.obj K) X.obj A.obj) ≪≫
      (rowZeroVerticallyDiscreteCotensorIso K).app ((ihom X.obj).obj A.obj)
    change IsIso e.hom
    infer_instance

-- The inverse recovers families of arrows for the walking-arrow target
-- and a source with two objects.
example :
    let K := (Δ[1] : SSet.{u})
    let X : CompleteSegalSpace.{u} :=
      ⟨constantDiscrete (ULift.{u} Bool), isCompleteSegalSpaceSpec_constantDiscrete _⟩
    let A := coherentNerveOnQCat.obj ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩
    let T := completeSegalSpaceSimplicialCotensor K A
    ∀ f : (Δ[0] : SSet.{u}) ⟶ (ihom K).obj (sHom X A),
      ∃ g : (Δ[0] : SSet.{u}) ⟶ sHom X T.obj, g ≫ cotensorComparison T.eval X = f := by
  intro K X A T f
  let c := cotensorComparison T.eval X
  let : IsIso c := T.isIso_comparison X
  refine ⟨f ≫ inv c, ?_⟩
  change (f ≫ inv c) ≫ c = f
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end LeanFormalizations.CompleteSegalSpaces
