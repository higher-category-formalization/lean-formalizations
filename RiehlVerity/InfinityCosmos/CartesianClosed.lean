module

public import RiehlVerity.InfinityCosmos.QuasicategoryExponentials

/-!
# Cartesian closed ∞-cosmoi

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.23
([author PDF](https://math.jhu.edu/~eriehl/elements.pdf#page=39)).
We recover evaluation from an enriched-natural family of hom isomorphisms.
A cartesian closed ∞-cosmos has chosen exponentials for its binary products,
and each fixed-exponent right adjoint preserves isofibrations. The native
quasicategory ∞-cosmos has this structure.

The recovery proof uses these Mathlib results.

* Kim Morrison (copyright (c) 2021) proves the [enriched identity law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L80-L93).
* Joël Riou (copyright (c) 2024) gives the [enriched hom equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L52-L64)
  and the [formula for postcomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L95-L98).
* Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou) give the
  [degreewise formulas for the cartesian tensor of simplicial sets](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L46-L62).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched MonoidalCategory SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]

namespace SimplicialExponential

variable {B D E : C}
variable (K : InfinityCosmos C) (α : ∀ X : C, sHom X E ≅ sHom (X ⨯ B) D)

/-- Recover evaluation by applying the hom isomorphism at `E` to its identity. -/
def evalOfHomIso : E ⨯ B ⟶ D := vertexEquiv (α E) (𝟙 E)

variable (naturality : ∀ X Y : C,
    sHomComp Y X E ≫ (α Y).hom =
      ((SimplicialBinaryProduct.fixedRight K B).map Y X ⊗ₘ (α X).hom) ≫
        sHomComp (Y ⨯ B) (X ⨯ B) D)

include naturality in
/-- The recovered evaluation induces the supplied comparison in every simplicial degree. -/
theorem exponentialComparison_evalOfHomIso (X : C) :
    exponentialComparison K (evalOfHomIso α) X = (α X).hom := by
  have evaluation : eHomEquiv SSet.{v} (evalOfHomIso α) = eId SSet.{v} E ≫ (α E).hom := by
    change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm
      (𝟙 _ ≫ eHomEquiv SSet.{v} (𝟙 E) ≫ (α E).hom)) = _
    rw [Equiv.apply_symm_apply, Category.id_comp, eHomEquiv_id]
  ext n p
  let i := (eId SSet.{v} E).app n PUnit.unit
  have h := congrArg (fun f ↦ f.app n (p, i)) (naturality E X)
  have compId : (sHomComp X E E).app n (p, i) = p :=
    congrArg (fun f ↦ f.app n p) (e_comp_id SSet.{v} X E)
  change (α X).hom.app n ((sHomComp X E E).app n (p, i)) =
    (sHomComp (X ⨯ B) (E ⨯ B) D).app n
      (((SimplicialBinaryProduct.fixedRight K B).map X E).app n p, (α E).hom.app n i) at h
  rw [compId] at h
  change (eHomWhiskerLeft SSet.{v} (X ⨯ B) (evalOfHomIso α)).app n
    (((SimplicialBinaryProduct.fixedRight K B).map X E).app n p) = _
  rw [eHomWhiskerLeft, evaluation]
  exact h.symm

/-- Enriched-natural hom isomorphisms exhibit an internal simplicial exponential. -/
def ofHomIso : SimplicialExponential K B D where
  obj := E
  eval := evalOfHomIso α
  isIso_comparison X := by
    rw [exponentialComparison_evalOfHomIso K α naturality X]
    exact (α X).isIso_hom

/-- The exponential constructed from the hom isomorphisms recovers them. -/
theorem ofHomIso_homIso (X : C) : (ofHomIso K α naturality).homIso X = α X := by
  apply Iso.ext
  exact exponentialComparison_evalOfHomIso K α naturality X

/-- Taking the identity at an existing exponential recovers its evaluation. -/
theorem evalOfHomIso_homIso (T : SimplicialExponential K B D) :
    evalOfHomIso T.homIso = T.eval := by
  change T.homEquiv T.obj (𝟙 T.obj) = _
  rw [T.homEquiv_apply, prod.map_id_id, Category.id_comp]

end SimplicialExponential

/-- Cartesian closed structure on an ∞-cosmos with chosen binary products. -/
structure CartesianClosed (K : InfinityCosmos C) where
  /-- An internal simplicial exponential for each exponent and target. -/
  exponential (B D : C) : SimplicialExponential K B D
  /-- Every fixed-exponent right adjoint preserves the chosen isofibrations. -/
  preserves_isofibrations (B : C) {D D' : C} {f : D ⟶ D'} (hf : K.isofibrations f) :
    K.isofibrations ((underlyingFunctor (SimplicialExponential.fixedExponent (exponential B))).map f)

namespace CartesianClosed

variable {K : InfinityCosmos C} (S : CartesianClosed K)

/-- The enriched right adjoint to taking the product with `B` on the right. -/
def fixedExponent (B : C) : EnrichedFunctor SSet.{v} C C :=
  SimplicialExponential.fixedExponent (S.exponential B)

/-- The transposition with `B` as exponent. -/
def transpose (X B D : C) : sHom (X ⨯ B) D ≅ sHom X (S.exponential B D).obj :=
  (S.exponential B D).transpose X

/-- The transposition with `X` as exponent, out of the same chosen product. -/
def transposeLeft (X B D : C) : sHom (X ⨯ B) D ≅ sHom B (S.exponential X D).obj :=
  (S.exponential X D).transposeLeft B

/-- The right transposition is enriched natural in all three variables. -/
theorem transpose_naturality_app {X X' B B' D D' : C} (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (f : (sHom (X ⨯ B) D).obj n) (w : (sHom D D').obj n) :
    (S.transpose X' B' D').hom.app n (SimplicialExponential.mapUncurried K n u v f w) =
      (S.exponential B D).mapCurried (S.exponential B' D') n u v
        ((S.transpose X B D).hom.app n f) w :=
  (S.exponential B D).transpose_naturality_app (S.exponential B' D') n u v f w

/-- The left transposition is enriched natural in all three variables. -/
theorem transposeLeft_naturality_app {X X' B B' D D' : C} (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (f : (sHom (X ⨯ B) D).obj n) (w : (sHom D D').obj n) :
    (S.transposeLeft X' B' D').hom.app n (SimplicialExponential.mapUncurried K n u v f w) =
      (S.exponential X D).mapCurried (S.exponential X' D') n v u
        ((S.transposeLeft X B D).hom.app n f) w :=
  (S.exponential X D).transposeLeft_naturality_app (S.exponential X' D') n u v f w

/-- The native quasicategory ∞-cosmos is cartesian closed, with powers given by cotensors. -/
def quasicategory : CartesianClosed quasicategoryInfinityCosmos.{u} where
  exponential := SimplicialExponential.quasicategory
  preserves_isofibrations := SimplicialExponential.quasicategory_fixedExponent_map_isIsofibration

end CartesianClosed

end

end LeanFormalizations.InfinityCosmos
