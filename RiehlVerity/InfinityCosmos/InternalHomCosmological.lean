module

public import LeanFormalizations.InfinityCosmos.CartesianClosed
public import LeanFormalizations.InfinityCosmos.CosmologicalFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits
import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction

/-!
# Internal homs as functor spaces

[Riehl–Verity, Elements, Proposition 1.3.4(iv), p. 28](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=42)
and [Remark 1.3.11, p. 30](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=44).

The chosen enriched right adjoint carries cotensors to cotensors via
the actual evaluation. At terminal input, its values are precisely the
functor spaces. The latter identification intertwines the joint action
on the internal hom with ordinary enriched composition in both variables.
The other clauses of 1.3.4 are separate.

Mathlib under Apache-2.0 (see LICENSES/Mathlib-Apache-2.0.txt):
[adjunctions from hom equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Basic.lean#L350-L362)
by Reid Barton, Johan Commelin and Bhavik Mehta and
[preservation of limits](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Limits.lean#L201-L209)
by Reid Barton and Johan Commelin (copyright 2019 Reid Barton),
[the terminal product criterion](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryFan.lean#L212-L219)
by Kim Morrison and Bhavik Mehta (copyright 2019 Kim Morrison),
[enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L88-L94)
by Joël Riou (copyright 2024), and
[uncurrying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L146-L204)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou
(copyright 2020 Kim Morrison).
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory
open scoped Simplicial

universe u v

namespace LeanFormalizations.InfinityCosmos.CartesianClosed

open SimplicialBinaryProduct SimplicialExponential

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
    {K : InfinityCosmos C} (S : CartesianClosed K) {T A A' B B' : C}

set_option backward.isDefEq.respectTransparency false in
/-- The chosen enriched exponent is the right adjoint to product on the right. -/
def productAdjunction (A : C) :
    underlyingFunctor (fixedRight K A) ⊣ underlyingFunctor (S.fixedExponent A) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦ ((S.exponential A Y).homEquiv X).symm
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ by
        change (S.exponential A Y).homEquiv X' (f ≫ g) =
          _ ≫ (S.exponential A Y).homEquiv X g
        rw [fixedRight_map, homEquiv_apply, homEquiv_apply, prod.map_map_assoc, Category.id_comp]
      homEquiv_naturality_right := fun {X Y Y'} f g ↦ by
        let p := ((S.exponential A Y).homEquiv X).symm f
        change ((S.exponential A Y').homEquiv X).symm (f ≫ g) =
          p ≫ (underlyingFunctor (SimplicialExponential.fixedExponent (S.exponential A))).map g
        rw [fixedExponent_map, Equiv.symm_apply_eq, homEquiv_apply,
          ← Category.id_comp (𝟙 A), ← prod.map_map_assoc, action_evaluate,
          Category.id_comp, prod.map_id_id, Category.id_comp, ← Category.assoc, ← homEquiv_apply]
        exact (congrArg (· ≫ g) (((S.exponential A Y).homEquiv X).apply_symm_apply f)).symm }

open MonoidalCategory MonoidalClosed

/-- Mapping cotensor evaluation under the fixed exponent amounts to
transposing twice, once in each order. -/
theorem fixedExponent_cotensor (A : C) (W : SSet.{v}) (B X : C) :
    IsIso (cotensorComparison
      ((K.cotensor W B).eval ≫ (S.fixedExponent A).map (K.cotensor W B).obj B) X) := by
  let P := K.cotensor W B
  let E := S.exponential A P.obj
  let D := S.exponential A B
  let e := E.homIso X ≪≫ P.homIso (X ⨯ A) ≪≫ (ihom W).mapIso (D.homIso X).symm
  let ev : W ⟶ sHom E.obj D.obj := P.eval ≫ (S.fixedExponent A).map P.obj B
  suffices h : cotensorComparison ev X = e.hom by
    exact h.symm ▸ (inferInstance : IsIso e.hom)
  apply (cancel_mono ((ihom W).map (D.homIso X).hom)).mp
  change _ = ((E.homIso X).hom ≫ (P.homIso (X ⨯ A)).hom ≫
      (ihom W).map (D.homIso X).inv) ≫ _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (ihom W).map_id,
    Category.comp_id]
  apply uncurry_injective
  rw [uncurry_natural_right, cotensorComparison, uncurry_curry, SimplicialCotensor.uncurry_homIso]
  ext n x
  rcases x with ⟨w, p⟩
  have h := E.actionHom_naturality_app D n p ((eId SSet.{v} A).app n PUnit.unit) (P.eval.app n w)
  have hid := congrArg (fun f ↦ f.app n PUnit.unit) ((fixedLeft K X).map_id A)
  change ((fixedLeft K X).map A A).app n ((eId SSet.{v} A).app n PUnit.unit) =
    (eId SSet.{v} (X ⨯ A)).app n PUnit.unit at hid
  rw [hid] at h
  exact h.trans (congrArg (fun c ↦ (sHomComp (X ⨯ A) P.obj B).app n (c, P.eval.app n w))
    (congrArg (fun f ↦ f.app n ((E.homIso X).hom.app n p)) (e_id_comp SSet.{v} (X ⨯ A) P.obj)))

/-- Proposition 1.3.4(iv) on the chosen enriched exponential action. -/
def fixedExponentCosmological (A : C) : CosmologicalFunctor K K := by
  let : (underlyingFunctor (S.fixedExponent A)).IsRightAdjoint :=
    (S.productAdjunction A).isRightAdjoint
  exact
    { enriched := S.fixedExponent A
      preservesIsofibrations := S.preserves_isofibrations A
      preservesTerminal := inferInstance
      preservesProducts := fun _ ↦ inferInstance
      preservesPullback := fun _ _ _ ↦ inferInstance
      preservesTower := fun _ _ ↦ inferInstance
      preservesCotensor := S.fixedExponent_cotensor A }

/-- Remove the terminal input from the uncurried hom. -/
def terminalProduct (hT : IsTerminal T) (A : C) : T ⨯ A ≅ A := by
  let : IsIso (prod.snd : T ⨯ A ⟶ A) :=
    (BinaryFan.isLimit_iff_isIso_snd hT _).mp ⟨limit.isLimit (pair T A)⟩
  exact asIso prod.snd

/-- Remark 1.3.11. The underlying quasicategory of the internal hom
is the simplicial functor space. -/
def underlyingHomIso (hT : IsTerminal T) (A B : C) :
    sHom T (S.exponential A B).obj ≅ sHom A B :=
  (S.exponential A B).homIso T ≪≫ precomposeIso (terminalProduct hT A).symm B

variable (hT : IsTerminal T)

/-- Restoring the terminal factor recovers the original uncurrying. -/
theorem underlyingHomIso_snd (A B : C) :
    (S.underlyingHomIso hT A B).hom ≫ eHomWhiskerRight SSet.{v} (prod.snd : T ⨯ A ⟶ A) B =
      ((S.exponential A B).homIso T).hom := by
  let e := precomposeIso (terminalProduct hT A) B
  change (((S.exponential A B).homIso T).hom ≫ e.inv) ≫ e.hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [HasBinaryProducts C] in
private theorem pre {X Y Z U : C} {n : SimplexCategoryᵒᵖ}
    (f : X ⟶ Y) (p : (sHom Y Z).obj n) (q : (sHom Z U).obj n) :
    (eHomWhiskerRight SSet.{v} f U).app n ((sHomComp Y Z U).app n (p, q)) =
      (sHomComp X Z U).app n ((eHomWhiskerRight SSet.{v} f Z).app n p, q) :=
  congrArg (fun g ↦ g.app n (p, q)) (eComp_eHomWhiskerRight SSet.{v} f Z U)

omit [HasBinaryProducts C] in
private theorem middle {X Y Z U : C} {n : SimplexCategoryᵒᵖ}
    (f : Y ⟶ Z) (p : (sHom X Y).obj n) (q : (sHom Z U).obj n) :
    (sHomComp X Z U).app n ((eHomWhiskerLeft SSet.{v} X f).app n p, q) =
      (sHomComp X Y U).app n (p, (eHomWhiskerRight SSet.{v} f U).app n q) :=
  SimplicialCotensor.assoc_app p ((eHomEquiv SSet.{v} f).app n PUnit.unit) q

/-- The comparison is natural in both variables on every simplex,
including simultaneous variation in the input and output. -/
theorem underlyingHomIso_naturality (n : SimplexCategoryᵒᵖ)
    (a : (sHom A' A).obj n) (p : (sHom T (S.exponential A B).obj).obj n)
    (b : (sHom B B').obj n) :
    (S.underlyingHomIso hT A' B').hom.app n
        ((sHomComp T (S.exponential A B).obj (S.exponential A' B').obj).app n
          (p, ((S.exponential A B).actionHom (S.exponential A' B')).app n (a, b))) =
      (sHomComp A' B B').app n ((sHomComp A' A B).app n
        (a, (S.underlyingHomIso hT A B).hom.app n p), b) := by
  let e := precomposeIso (terminalProduct hT A') B'
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app n)).injective
  have restore {L M : C} (x : (sHom T (S.exponential L M).obj).obj n) :
      (eHomWhiskerRight SSet.{v} (prod.snd : T ⨯ L ⟶ L) M).app n
        ((S.underlyingHomIso hT L M).hom.app n x) =
          ((S.exponential L M).homIso T).hom.app n x :=
    congrArg (fun f ↦ f.app n x) (S.underlyingHomIso_snd hT L M)
  have hs : (eHomWhiskerLeft SSet.{v} (T ⨯ A') (prod.snd : T ⨯ A ⟶ A)).app n
      (((fixedLeft K T).map A' A).app n a) =
      (eHomWhiskerRight SSet.{v} (prod.snd : T ⨯ A' ⟶ A') A).app n a :=
    congrArg (fun f ↦ f.app n ((eId SSet.{v} T).app n PUnit.unit, a)) (mapHom_snd K)
  change (eHomWhiskerRight SSet.{v} (prod.snd : T ⨯ A' ⟶ A') B').app n _ =
    (eHomWhiskerRight SSet.{v} (prod.snd : T ⨯ A' ⟶ A') B').app n _
  rw [restore, actionHom_naturality_app, pre, pre, ← hs]
  erw [middle (prod.snd : T ⨯ A ⟶ A) (X := T ⨯ A') (U := B)
    (((fixedLeft K T).map A' A).app n a) ((S.underlyingHomIso hT A B).hom.app n p), restore]

end

end LeanFormalizations.InfinityCosmos.CartesianClosed
