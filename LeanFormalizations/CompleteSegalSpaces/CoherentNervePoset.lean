module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveLocalEquivalenceCriterion
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The coherent nerve counit on poset nerves

The bisimplicial coherent nerve of an ordinary poset is vertically discrete:
vertical edges in the ordinal groupoid force equality of their images in
the poset. This yields an isomorphism for the realization–nerve counit at
these quasicategories and verifies the local-equivalence criterion for
this class of sources in Riehl–Verity, *Elements of ∞-Category Theory*, E.2.2(ii).
-/

@[expose] public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Enriched
open Limits (IsTerminal)
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

set_option backward.isDefEq.respectTransparency false in
private theorem hom_to_poset_nerve_ext {P : Type u} [Preorder P] {X : SSet.{u}}
    {f g : X ⟶ nerve P} (h : ∀ x, f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x) : f = g := by
  ext m x i
  let θ : ⦋0⦌ ⟶ m.unop := SimplexCategory.const _ _ i
  have hi := h (X.map θ.op x)
  rw [f.naturality_apply θ.op, g.naturality_apply θ.op] at hi
  exact congrArg nerveEquiv hi

set_option backward.isDefEq.respectTransparency false in
private theorem ordinalGroupoid_map_to_poset_nerve_vertices_eq {P : Type u} [PartialOrder P]
    {n : SimplexCategory} (f : ordinalGroupoidNerve.obj n ⟶ nerve P)
    (x y : (ordinalGroupoidNerve.obj n) _⦋0⦌) : f.app (op ⦋0⦌) x = f.app (op ⦋0⦌) y := by
  let D := Codiscrete (ULift.{u} (Fin (n.len + 1)))
  change nerve D ⟶ nerve P at f
  obtain ⟨a, rfl⟩ := (@nerveEquiv D _).symm.surjective x
  obtain ⟨b, rfl⟩ := (@nerveEquiv D _).symm.surjective y
  let ab := (nerve.edgeMk (Codiscrete.iso a b).hom).map f
  let ba := (nerve.edgeMk (Codiscrete.iso b a).hom).map f
  exact nerveEquiv.injective (le_antisymm (leOfHom (nerve.homEquiv ab)) (leOfHom (nerve.homEquiv ba)))

set_option backward.isDefEq.respectTransparency false in
private theorem poset_nerve_pre_vertical_endomorphism {P : Type u} [PartialOrder P]
    (m n : SimplexCategory) (θ : n ⟶ n)
    (f : SSet.stdSimplex.obj m ⊗ ordinalGroupoidNerve.obj n ⟶ nerve P) :
    (SSet.stdSimplex.obj m ◁ ordinalGroupoidNerve.map θ) ≫ f = f := by
  apply hom_to_poset_nerve_ext
  rintro ⟨a, b⟩
  let k : ordinalGroupoidNerve.obj n ⟶ SSet.stdSimplex.obj m ⊗ ordinalGroupoidNerve.obj n :=
    lift (SSet.const a) (𝟙 _)
  have hk (b' : (ordinalGroupoidNerve.obj n) _⦋0⦌) : k.app (op ⦋0⦌) b' = (a, b') := by
    have hzero : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ :=
      SimplexCategory.isTerminalZero.hom_ext _ _
    change ((SSet.stdSimplex.obj m).map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op a, b') = (a, b')
    rw [hzero]
    simp
  change f.app (op ⦋0⦌) (a, (ordinalGroupoidNerve.map θ).app (op ⦋0⦌) b) = f.app (op ⦋0⦌) (a, b)
  simpa only [SSet.comp_app, types_comp_apply, hk] using
    (ordinalGroupoid_map_to_poset_nerve_vertices_eq (k ≫ f)
      ((ordinalGroupoidNerve.map θ).app (op ⦋0⦌) b) b)

set_option backward.isDefEq.respectTransparency false in
/-- The coherent nerve of a poset is vertically discrete via the actual
counit of the vertically discrete–zero-row adjunction. -/
theorem isIso_verticallyDiscreteCounit_poset_nerve (P : Type u) [PartialOrder P] :
    IsIso (verticallyDiscreteAdjRowZero.counit.app (coherentNerve.obj (nerve P))) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro m
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro n
  rw [verticallyDiscreteAdjRowZero_counit_app]
  let X := (coherentNerve.obj (nerve P)).obj m
  let d := SimplexCategory.isTerminalZero.from n.unop
  let i : ⦋0⦌ ⟶ n.unop := SimplexCategory.const _ _ 0
  have hd : i ≫ d = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  have hl (x : X.obj (op ⦋0⦌)) : X.map i.op (X.map d.op x) = x := by
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp, hd, op_id, X.map_id]
    rfl
  have hr (x : X.obj n) : X.map d.op (X.map i.op x) = x := by
    rw [← ConcreteCategory.comp_apply, ← X.map_comp, ← op_comp]
    apply (coherentNerveSimplexEquiv (nerve P) m.unop n.unop).injective
    rw [coherentNerveSimplexEquiv_vertical]
    exact poset_nerve_pre_vertical_endomorphism m.unop n.unop (d ≫ i) _
  exact (isIso_iff_bijective _).2 ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual coherent realization–nerve counit is an isomorphism at the
ordinary nerve of every partially ordered type. -/
theorem isIso_coherentNerveCounit_poset_nerve (P : Type u) [PartialOrder P] :
    IsIso (coherentNerveAdjunction.counit.app (nerve P)) := by
  let A := nerve P
  let X := coherentNerve.obj A
  let a := verticallyDiscreteAdjRowZero.{u}
  let e := verticallyDiscreteRealizationIso.{u}
  let j := coherentNerveAdjunction.homEquiv (verticallyDiscrete.obj A) A (e.hom.app A)
  let : IsIso (a.counit.app X) := isIso_verticallyDiscreteCounit_poset_nerve P
  have hJ : j = verticallyDiscrete.map (coherentNerveCompRowZeroIso.inv.app A) ≫ a.counit.app X := by
    have h := congrArg (a.homEquiv A X).symm (verticallyDiscreteRealizationIso_hom_mate_comp A)
    rw [Equiv.symm_apply_apply] at h
    exact h
  let : IsIso j := by rw [hJ]; infer_instance
  have h := Equiv.symm_apply_apply (coherentNerveAdjunction.homEquiv (verticallyDiscrete.obj A) A)
    (e.hom.app A)
  have hj : coherentNerveRealization.map j ≫ coherentNerveAdjunction.counit.app A = e.hom.app A := h
  have : IsIso (coherentNerveRealization.map j ≫ coherentNerveAdjunction.counit.app A) := by
    rw [hj]
    infer_instance
  exact IsIso.of_isIso_comp_left (coherentNerveRealization.map j) (coherentNerveAdjunction.counit.app A)

-- Use the same native quasicategory enrichment as the coherent nerve functor.
local instance (priority := high + 1) posetNerveQCatEnrichedCategory :
    EnrichedCategory SSet.{u} SSet.QCat.{u} := nativeNerveQCatEnrichedCategory

set_option backward.isDefEq.respectTransparency false in
/-- The coherent nerve is a categorical equivalence on every simplicial hom
out of the nerve of a poset. -/
theorem coherentNerveNative_hom_categoricalEquivalence_of_poset (P : Type u) [PartialOrder P]
    (B : SSet.QCat.{u}) :
    SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map ⟨nerve P, inferInstance⟩ B) := by
  let : IsIso (coherentNerveAdjunction.counit.app (nerve P)) := isIso_coherentNerveCounit_poset_nerve P
  exact (coherentNerveCounit_categoricalEquivalence_iff_native_homs ⟨nerve P, inferInstance⟩).1
    (SSet.categoricalEquivalences.of_isIso _) B

-- Test the two actual native hom comparisons out of the walking arrow,
-- with the directed three-vertex nerve as target.
set_option backward.isDefEq.respectTransparency false in
example :
    let A : SSet.QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
    let B : SSet.QCat.{0} := ⟨nerve (Fin 3), inferInstance⟩
    SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map A B) ∧
      SSet.categoricalEquivalences (rowZeroNativeEnrichedFunctor.map
        (coherentNerveNativeEnrichedFunctor.obj A) (coherentNerveNativeEnrichedFunctor.obj B)) := by
  intro A B
  have h : SSet.categoricalEquivalences (coherentNerveNativeEnrichedFunctor.map A B) :=
    coherentNerveNative_hom_categoricalEquivalence_of_poset (Fin 2) B
  exact ⟨h, (coherentNerveNative_hom_categoricalEquivalence_iff_zeroRow A B).1 h⟩

end LeanFormalizations.CompleteSegalSpaces
