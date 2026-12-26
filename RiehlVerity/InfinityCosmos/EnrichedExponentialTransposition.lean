module

public import RiehlVerity.InfinityCosmos.SimplicialExponentialAction
public import Mathlib.CategoryTheory.Enriched.Opposite

import RiehlVerity.InfinityCosmos.SimplicialCotensorAction

/-!
# Enriched two-variable transposition

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.23.
The two transpositions out of the simplicial hom on a product and their
comparison are simultaneously natural in the parameter, exponent and target.
Families of supplied exponentials give the fixed-exponent and fixed-target
enriched functors.

The proofs use Mathlib's
[enriched identities and associativity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L80-L105)
by Kim Morrison (copyright (c) 2021 Kim Morrison),
[enriched opposite composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Opposite.lean#L59-L77)
and [its ordinary hom equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Opposite.lean#L125-L134)
by Daniel Carranza (copyright (c) 2024 Daniel Carranza),
[enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L67-L116)
by Joël Riou (copyright (c) 2024 Joël Riou), and
[cartesian lifting](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L232-L265)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz).
All rights reserved. Mathlib and adapted portions are licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched SimplicialCategory MonoidalCategory Opposite
open CartesianMonoidalCategory (lift comp_lift toUnit comp_toUnit toUnit_unit)

universe v u

namespace LeanFormalizations.InfinityCosmos.SimplicialExponential

open SimplicialBinaryProduct
open SimplicialCotensor (assoc_app)

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
variable {K : InfinityCosmos C} {B B' D D' X X' : C}
variable (T : SimplicialExponential K B D) (U : SimplicialExponential K B' D')
variable (S : SimplicialExponential K X D) (R : SimplicialExponential K X' D')

omit [HasBinaryProducts C] in
private theorem id_comp_app {A E : C} {n : SimplexCategoryᵒᵖ} (a : (sHom A E).obj n) :
    (sHomComp A A E).app n ((eId SSet.{v} A).app n PUnit.unit, a) = a :=
  congrArg (fun f ↦ f.app n a) (e_id_comp SSet.{v} A E)

omit [HasBinaryProducts C] in
private theorem comp_id_app {A E : C} {n : SimplexCategoryᵒᵖ} (a : (sHom A E).obj n) :
    (sHomComp A E E).app n (a, (eId SSet.{v} E).app n PUnit.unit) = a :=
  congrArg (fun f ↦ f.app n a) (e_comp_id SSet.{v} A E)

/-- The covariant enriched right adjoint for a fixed exponent. -/
def fixedExponent (E : ∀ D : C, SimplicialExponential K B D) : EnrichedFunctor SSet.{v} C C where
  obj D := (E D).obj
  map D D' := lift (toUnit _ ≫ eId SSet.{v} B) (𝟙 _) ≫ (E D).actionHom (E D')
  map_id D := (E D).actionHom_id
  map_comp D D' D'' := by
    ext n q
    rcases q with ⟨b, b'⟩
    let i := (eId SSet.{v} B).app n PUnit.unit
    have h := (E D).actionHom_comp_app (E D') (E D'') n i b i b'
    rw [comp_id_app] at h
    exact h

/-- The contravariant enriched functor for a fixed target, on the enriched opposite. -/
def fixedTarget (E : ∀ B : C, SimplicialExponential K B D) : EnrichedFunctor SSet.{v} Cᵒᵖ C where
  obj B := (E B.unop).obj
  map B B' := lift (𝟙 _) (toUnit _ ≫ eId SSet.{v} D) ≫ (E B.unop).actionHom (E B'.unop)
  map_id B := (E B.unop).actionHom_id
  map_comp B B' B'' := by
    rw [eComp_op_eq, Category.assoc]
    ext n q
    rcases q with ⟨a, a'⟩
    let i := (eId SSet.{v} D).app n PUnit.unit
    have h := (E B.unop).actionHom_comp_app (E B'.unop) (E B''.unop) n a i a' i
    rw [comp_id_app] at h
    exact h

/-- The ordinary fixed-exponent functor acts by transposing postcomposition. -/
theorem fixedExponent_map (E : ∀ D : C, SimplicialExponential K B D) (b : D ⟶ D') :
    (underlyingFunctor (fixedExponent E)).map b = (E D).action (E D') (𝟙 B) b := by
  apply (eHomEquiv SSet.{v}).symm_apply_eq.mpr
  change eHomEquiv SSet.{v} b ≫ (lift (toUnit _ ≫ eId SSet.{v} B) (𝟙 _) ≫ (E D).actionHom (E D')) = _
  rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit,
    toUnit_unit, Category.id_comp]
  have h := (E D).vertex_actionHom (E D') (𝟙 B) b
  rw [eHomEquiv_id] at h
  exact h

/-- The ordinary fixed-target functor acts by transposing precomposition. -/
theorem fixedTarget_map (E : ∀ B : C, SimplicialExponential K B D) (a : B' ⟶ B) :
    (underlyingFunctor (fixedTarget E)).map a.op = (E B).action (E B') a (𝟙 D) := by
  apply (eHomEquiv SSet.{v}).symm_apply_eq.mpr
  change eHomEquiv SSet.{v} a ≫ (lift (𝟙 _) (toUnit _ ≫ eId SSet.{v} D) ≫ (E B).actionHom (E B')) = _
  rw [← Category.assoc, comp_lift, Category.comp_id, ← Category.assoc, comp_toUnit,
    toUnit_unit, Category.id_comp]
  have h := (E B).vertex_actionHom (E B') a (𝟙 D)
  rw [eHomEquiv_id] at h
  exact h

/-- The transpose into the power by the second input. -/
def transpose (X : C) : sHom (X ⨯ B) D ≅ sHom X T.obj := (T.homIso X).symm

/-- The transpose into the power by the first input, from the same uncurried hom. -/
def transposeLeft (B : C) : sHom (X ⨯ B) D ≅ sHom B S.obj := (S.homIsoLeft B).symm

/-- The comparison of the two curried homs via the original product. -/
def transposeComparison : sHom X T.obj ≅ sHom B S.obj := T.homIso X ≪≫ S.transposeLeft B

/-- The comparison carries the first transpose to the second transpose. -/
theorem transpose_comp_comparison :
    (T.transpose X).hom ≫ (T.transposeComparison S).hom = (S.transposeLeft B).hom := by
  change (T.homIso X).inv ≫ (T.homIso X).hom ≫ (S.transposeLeft B).hom = _
  rw [Iso.inv_hom_id_assoc]

/-- Change the two input simplices by the simplicial product and compose
with the simplex in the target. -/
def mapUncurried (K : InfinityCosmos C) (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (f : (sHom (X ⨯ B) D).obj n) (w : (sHom D D').obj n) : (sHom (X' ⨯ B') D').obj n :=
  (sHomComp (X' ⨯ B') D D').app n
    ((sHomComp (X' ⨯ B') (X ⨯ B) D).app n ((mapHom K X' B' X B).app n (u, v), f), w)

/-- Change the parameter by precomposition and apply the joint exponential action. -/
def mapCurried (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (p : (sHom X T.obj).obj n) (w : (sHom D D').obj n) : (sHom X' U.obj).obj n :=
  (sHomComp X' T.obj U.obj).app n ((sHomComp X' X T.obj).app n (u, p), (T.actionHom U).app n (v, w))

private theorem product_factor_app (K : InfinityCosmos C) {n : SimplexCategoryᵒᵖ}
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n) :
    (sHomComp (X' ⨯ B') (X' ⨯ B) (X ⨯ B)).app n
      (((fixedLeft K X').map B' B).app n v, ((fixedRight K B).map X' X).app n u) =
        (mapHom K X' B' X B).app n (u, v) := by
  have h := mapHom_comp_app K n ((eId SSet.{v} X').app n PUnit.unit) v u ((eId SSet.{v} B).app n PUnit.unit)
  rw [id_comp_app, comp_id_app] at h
  exact h.symm

/-- Uncurrying commutes with simultaneous changes of parameter, exponent and target. -/
theorem uncurry_naturality_app (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (p : (sHom X T.obj).obj n) (w : (sHom D D').obj n) :
    (U.homIso X').hom.app n (T.mapCurried U n u v p w) =
      mapUncurried K n u v ((T.homIso X).hom.app n p) w := by
  rw [mapCurried, T.actionHom_naturality_app]
  have h := congrArg (fun f ↦ f.app n (u, p)) (T.homIso_naturality (Y := X') (X := X))
  let a : (sHom (X' ⨯ B') (X' ⨯ B)).obj n := ((fixedLeft K X').map B' B).app n v
  let b : (sHom (X' ⨯ B) (X ⨯ B)).obj n := ((fixedRight K B).map X' X).app n u
  let c : (sHom (X ⨯ B) D).obj n := (T.homIso X).hom.app n p
  change (T.homIso X').hom.app n ((sHomComp X' X T.obj).app n (u, p)) =
    (sHomComp (X' ⨯ B) (X ⨯ B) D).app n (b, c) at h
  change (sHomComp (X' ⨯ B') D D').app n
    ((sHomComp (X' ⨯ B') (X' ⨯ B) D).app n
      (a, (T.homIso X').hom.app n ((sHomComp X' X T.obj).app n (u, p))), w) = _
  rw [h, ← assoc_app]
  exact congrArg (fun q ↦ (sHomComp (X' ⨯ B') D D').app n
    ((sHomComp (X' ⨯ B') (X ⨯ B) D).app n (q, c), w)) (product_factor_app K u v)

omit [HasBinaryProducts C] in
private theorem pre_comp_app {A A' E G : C} {n : SimplexCategoryᵒᵖ}
    (e : A' ⟶ A) (f : (sHom A E).obj n) (g : (sHom E G).obj n) :
    (eHomWhiskerRight SSet.{v} e G).app n ((sHomComp A E G).app n (f, g)) =
      (sHomComp A' E G).app n ((eHomWhiskerRight SSet.{v} e E).app n f, g) :=
  congrArg (fun k ↦ k.app n (f, g)) (eComp_eHomWhiskerRight SSet.{v} e E G)

omit [HasBinaryProducts C] in
private theorem middle_comp_app {A E F G : C} {n : SimplexCategoryᵒᵖ}
    (e : E ⟶ F) (f : (sHom A E).obj n) (g : (sHom F G).obj n) :
    (sHomComp A F G).app n ((eHomWhiskerLeft SSet.{v} A e).app n f, g) =
      (sHomComp A E G).app n (f, (eHomWhiskerRight SSet.{v} e G).app n g) :=
  assoc_app f ((eHomEquiv SSet.{v} e).app n PUnit.unit) g

private theorem mapUncurried_braiding (K : InfinityCosmos C) (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (f : (sHom (B ⨯ X) D).obj n) (w : (sHom D D').obj n) :
    (eHomWhiskerRight SSet.{v} (prod.braiding X' B').hom D').app n (mapUncurried K n v u f w) =
      mapUncurried K n u v ((eHomWhiskerRight SSet.{v} (prod.braiding X B).hom D).app n f) w := by
  have h : (eHomWhiskerLeft SSet.{v} (X' ⨯ B') (prod.braiding X B).hom).app n
        ((mapHom K X' B' X B).app n (u, v)) =
      (eHomWhiskerRight SSet.{v} (prod.braiding X' B').hom (B ⨯ X)).app n
        ((mapHom K B' X' B X).app n (v, u)) :=
    congrArg (fun k ↦ k.app n (u, v)) (mapHom_braiding K X' B' X B)
  rw [mapUncurried, mapUncurried, pre_comp_app, pre_comp_app, ← h, middle_comp_app]

/-- Swapped uncurrying is natural for the same product action in source order. -/
theorem uncurryLeft_naturality_app (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (q : (sHom B S.obj).obj n) (w : (sHom D D').obj n) :
    (R.homIsoLeft B').hom.app n (S.mapCurried R n v u q w) =
      mapUncurried K n u v ((S.homIsoLeft B).hom.app n q) w := by
  change (eHomWhiskerRight SSet.{v} (prod.braiding X' B').hom D').app n
    ((R.homIso B').hom.app n (S.mapCurried R n v u q w)) = _
  rw [S.uncurry_naturality_app R]
  exact mapUncurried_braiding K n u v ((S.homIso B).hom.app n q) w

private theorem iso_hom_inv_app {P Q : SSet.{v}} (i : P ≅ Q) {n : SimplexCategoryᵒᵖ}
    (a : P.obj n) : i.inv.app n (i.hom.app n a) = a :=
  congrArg (fun k ↦ k.app n a) i.hom_inv_id

private theorem iso_inv_hom_app {P Q : SSet.{v}} (i : P ≅ Q) {n : SimplexCategoryᵒᵖ}
    (a : Q.obj n) : i.hom.app n (i.inv.app n a) = a :=
  congrArg (fun k ↦ k.app n a) i.inv_hom_id

/-- Transposing after changing all three inputs equals changing them on the curried hom. -/
theorem transpose_naturality_app (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (f : (sHom (X ⨯ B) D).obj n) (w : (sHom D D').obj n) :
    (U.transpose X').hom.app n (mapUncurried K n u v f w) =
      T.mapCurried U n u v ((T.transpose X).hom.app n f) w := by
  have h := T.uncurry_naturality_app U n u v ((T.homIso X).inv.app n f) w
  rw [iso_inv_hom_app] at h
  exact (congrArg ((U.homIso X').inv.app n) h).symm.trans (iso_hom_inv_app (U.homIso X') _)

/-- Transposing in the other product order obeys the same naturality equation. -/
theorem transposeLeft_naturality_app (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (f : (sHom (X ⨯ B) D).obj n) (w : (sHom D D').obj n) :
    (R.transposeLeft B').hom.app n (mapUncurried K n u v f w) =
      S.mapCurried R n v u ((S.transposeLeft B).hom.app n f) w := by
  have h := S.uncurryLeft_naturality_app R n u v ((S.homIsoLeft B).inv.app n f) w
  rw [iso_inv_hom_app] at h
  exact (congrArg ((R.homIsoLeft B').inv.app n) h).symm.trans (iso_hom_inv_app (R.homIsoLeft B') _)

/-- The comparison between the two curried homs is natural in the same three variables. -/
theorem transposeComparison_naturality_app (n : SimplexCategoryᵒᵖ)
    (u : (sHom X' X).obj n) (v : (sHom B' B).obj n)
    (p : (sHom X T.obj).obj n) (w : (sHom D D').obj n) :
    (U.transposeComparison R).hom.app n (T.mapCurried U n u v p w) =
      S.mapCurried R n v u ((T.transposeComparison S).hom.app n p) w := by
  change (R.transposeLeft B').hom.app n ((U.homIso X').hom.app n (T.mapCurried U n u v p w)) = _
  rw [T.uncurry_naturality_app, S.transposeLeft_naturality_app]
  rfl

end

end LeanFormalizations.InfinityCosmos.SimplicialExponential
