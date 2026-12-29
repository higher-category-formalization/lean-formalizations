module

public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryTransposition

/-!
# Restriction along an internal indexing functor

Riehl–Verity, *Elements of ∞-Category Theory*,
[Definition 2.3.1](https://math.jhu.edu/~eriehl/elements.pdf#page=64) and the
[square in Definition 2.4.5](https://math.jhu.edu/~eriehl/elements.pdf#page=74).
The chosen exponentials give internal diagram objects, restriction of families,
and the constant-diagram square in the homotopy 2-category.

We use these Mathlib APIs.

* Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison) give the
  [binary-product projections, extensionality, and pairing](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L57-L106),
  [product map and composition laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L130-L186),
  and [terminal maps and their uniqueness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L109-L122).
* Tim Baumann, Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison)
  give the [functor laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Basic.lean#L42-L49).
  Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison) give the
  [opposite category formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Opposites.lean#L87-L92).
* Stephen Morgan, Kim Morrison, Johannes Hölzl and Reid Barton (copyright (c) 2017
  Kim Morrison) give the [category laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Basic.lean#L234-L241).
  Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn (copyright (c)
  2017 Kim Morrison) give the [bundled isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L48-L63).
* Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation)
  give [injectivity of equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L177)
  and the [inverse law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L247).
* Yuma Mizuno (copyright (c) 2022) gives
  [strict bicategory associativity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L42-L47).
  Mario Carneiro and Emily Riehl (copyright (c) 2025 Mario Carneiro) construct the
  [strict bicategory of a `Cat`-enriched ordinary category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L317-L335).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.InternalDiagramRestriction

open HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
variable {K : InfinityCosmos C} (S : CartesianClosed K) {I J L T X Y : C}

/-- The object of internally `J`-indexed diagrams in `A`. -/
abbrev diagrams (J A : C) : C := (S.exponential J A).obj

/-- Restriction is the fixed-target action of the chosen exponentials. -/
def restriction (A : C) (k : I ⟶ J) : diagrams S J A ⟶ diagrams S I A :=
  (underlyingFunctor (SimplicialExponential.fixedTarget (fun B ↦ S.exponential B A))).map k.op

private theorem homEquiv_comp (A B : C) (f : X ⟶ Y) (d : Y ⟶ diagrams S B A) :
    (S.exponential B A).homEquiv X (f ≫ d) =
      prod.map f (𝟙 B) ≫ (S.exponential B A).homEquiv Y d := by
  simp only [SimplicialExponential.homEquiv_apply, prod.map_map_assoc, Category.comp_id]

/-- After uncurrying, restriction of any family precomposes with `id_X × k`. -/
theorem restriction_evaluate (A : C) (k : I ⟶ J) (d : X ⟶ diagrams S J A) :
    (S.exponential I A).homEquiv X (d ≫ restriction S A k) =
      prod.map (𝟙 X) k ≫ (S.exponential J A).homEquiv X d := by
  rw [homEquiv_comp, restriction, SimplicialExponential.fixedTarget_map,
    SimplicialExponential.homEquiv_apply, SimplicialExponential.action_evaluate, Category.comp_id,
    SimplicialExponential.homEquiv_apply]
  simp only [prod.map_map_assoc, Category.comp_id, Category.id_comp]

/-- Restriction along the identity is the identity on the chosen power. -/
@[simp]
theorem restriction_id (A : C) : restriction S A (𝟙 I) = 𝟙 (diagrams S I A) := by
  rw [restriction, CategoryTheory.op_id]
  exact (underlyingFunctor (SimplicialExponential.fixedTarget
    (fun B ↦ S.exponential B A))).map_id (Opposite.op I)

/-- Restriction reverses the order of composition of index maps. -/
theorem restriction_comp (A : C) (k : I ⟶ J) (l : J ⟶ L) :
    restriction S A (k ≫ l) = restriction S A l ≫ restriction S A k := by
  rw [restriction, CategoryTheory.op_comp]
  exact (underlyingFunctor (SimplicialExponential.fixedTarget
    (fun B ↦ S.exponential B A))).map_comp l.op k.op

/-- The chosen power by a terminal object is isomorphic to its target.
The comparison evaluates at the unique point, and its inverse transposes the first projection. -/
def terminalIso (hT : IsTerminal T) (A : C) : diagrams S T A ≅ A := by
  let E := S.exponential T A
  let p : E.obj ⟶ E.obj ⨯ T := prod.lift (𝟙 E.obj) (hT.from E.obj)
  let i : A ⟶ E.obj := (E.homEquiv A).symm prod.fst
  have hi : prod.map i (𝟙 T) ≫ E.eval = prod.fst :=
    (E.eq_homEquiv_symm_iff _ _).mp rfl
  refine ⟨p ≫ E.eval, i, ?_, ?_⟩
  · apply (E.homEquiv E.obj).injective
    rw [E.homEquiv_apply, E.homEquiv_apply, prod.map_id_id, Category.id_comp]
    have hp : prod.fst ≫ p = 𝟙 (E.obj ⨯ T) := by
      apply prod.hom_ext
      · simp only [p, Category.assoc, prod.lift_fst, Category.comp_id, Category.id_comp]
      · exact hT.hom_ext _ _
    calc
      _ = prod.map (p ≫ E.eval) (𝟙 T) ≫ (prod.map i (𝟙 T) ≫ E.eval) := by
        simp only [prod.map_map_assoc, Category.comp_id]
      _ = E.eval := by rw [hi, prod.map_fst, ← Category.assoc, hp, Category.id_comp]
  · have lift_map : prod.lift (𝟙 A) (hT.from A) ≫ prod.map i (𝟙 T) = i ≫ p := by
      simp only [p, prod.lift_map, prod.comp_lift, Category.id_comp, Category.comp_id, hT.comp_from]
    rw [← Category.assoc, ← lift_map, Category.assoc, hi, prod.lift_fst]

/-- The forward terminal-power comparison evaluates at the unique terminal coordinate. -/
theorem terminalIso_hom (hT : IsTerminal T) (A : C) :
    (terminalIso S hT A).hom =
      prod.lift (𝟙 (diagrams S T A)) (hT.from (diagrams S T A)) ≫ (S.exponential T A).eval :=
  rfl

/-- The inverse terminal-power comparison transposes the first projection. -/
theorem terminalIso_inv (hT : IsTerminal T) (A : C) :
    (terminalIso S hT A).inv = ((S.exponential T A).homEquiv A).symm prod.fst :=
  rfl

/-- The constant diagram is induced by the map from the index to the terminal object. -/
def constant (hT : IsTerminal T) (J A : C) : A ⟶ diagrams S J A :=
  (terminalIso S hT A).inv ≫ restriction S A (hT.from J)

/-- A constant family evaluates by projecting to its parameter and applying the summit map. -/
theorem constant_evaluate (hT : IsTerminal T) (J A : C) (s : X ⟶ A) :
    (S.exponential J A).homEquiv X (s ≫ constant S hT J A) = prod.fst ≫ s := by
  rw [constant, ← Category.assoc, restriction_evaluate, homEquiv_comp, terminalIso_inv,
    Equiv.apply_symm_apply]
  simp only [prod.map_fst, prod.map_fst_assoc, Category.id_comp]

/-- The two constant-diagram maps commute with restriction. -/
theorem constant_restriction (hT : IsTerminal T) (A : C) (k : I ⟶ J) :
    constant S hT I A = constant S hT J A ≫ restriction S A k := by
  simp only [constant, Category.assoc, ← restriction_comp, hT.comp_from]

/-- The internal restriction 1-cell in the native homotopy 2-category. -/
abbrev restriction₂ (A : C) (k : I ⟶ J) : of (diagrams S J A) ⟶ of (diagrams S I A) :=
  ofHom (restriction S A k)

/-- The fixed-target case of the native joint power functor has the chosen restriction as its object. -/
theorem powerFunctor_obj_restriction (A : C) (k : I ⟶ J) :
    (powerFunctor S I J A A).obj (ofHom k, ofHom (𝟙 A)) = restriction₂ S A k := by
  rw [powerFunctor_obj, restriction₂, restriction, SimplicialExponential.fixedTarget_map]

/-- The constant-diagram 1-cell in the native homotopy 2-category. -/
abbrev constant₂ (hT : IsTerminal T) (J A : C) : of A ⟶ of (diagrams S J A) :=
  ofHom (constant S hT J A)

/-- The internal constant-diagram square commutes in the native homotopy 2-category. -/
theorem constant_restriction₂ (hT : IsTerminal T) (A : C) (k : I ⟶ J) :
    constant₂ S hT I A = constant₂ S hT J A ≫ restriction₂ S A k :=
  constant_restriction S hT A k

/-- The internal constant-diagram square commutes after any summit 1-cell. -/
theorem restrictedBase₂ (hT : IsTerminal T) (A : C) (k : I ⟶ J)
    {D : HomotopyTwoCategory C} (s : D ⟶ of A) :
    s ≫ constant₂ S hT I A = (s ≫ constant₂ S hT J A) ≫ restriction₂ S A k :=
  (congrArg (s ≫ ·) (constant_restriction₂ S hT A k)).trans
    (Bicategory.Strict.assoc s (constant₂ S hT J A) (restriction₂ S A k)).symm

end

end LeanFormalizations.InfinityCosmos.InternalDiagramRestriction
