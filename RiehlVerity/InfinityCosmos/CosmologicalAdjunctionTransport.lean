module

public import LeanFormalizations.InfinityCosmos.CosmologicalAdjunctionTransportCore
public import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoCategory

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Transport of adjunctions between fixed 1-cells

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 10.3.6(iii),
preservation and reflection for two given 1-cells. Local fullness lifts
the specified unit and counit after changing endpoints. Local faithfulness
reflects both triangle identities.

The triangle calculations adapt the zigzag arguments in Mathlib's
[`Bicategory/Adjunction/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L358-L401)
by Yuma Mizuno and Fernando Chu. Copyright (c) 2023 Yuma Mizuno.
All rights reserved. The adapted portion is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are
licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory
open scoped Simplicial

universe u v w u' v' w'

namespace LeanFormalizations

noncomputable section

open InfinityCosmos InfinityCosmos.HomotopyTwoCategory

namespace CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- The ordinary zero-row maps between the native objects are adjoint
exactly when the original maps of complete Segal spaces are. -/
theorem rowZero_nonempty_adjunction_iff {X Y : CompleteSegalSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom g)) ↔ Nonempty
      (Bicategory.Adjunction (ofHom (rowZeroOnCompleteSegalSpaces.map f))
        (ofHom (rowZeroOnCompleteSegalSpaces.map g))) := by
  have h := rowZeroCosmologicalFunctor_isBiequivalence.nonempty_adjunction_iff (ofHom f) (ofHom g)
  change _ ↔ Nonempty (Bicategory.Adjunction
    (ofHom ((underlyingFunctor rowZeroNativeEnrichedFunctor).map f))
    (ofHom ((underlyingFunctor rowZeroNativeEnrichedFunctor).map g))) at h
  rw [rowZeroEnrichedUnderlying_map, rowZeroEnrichedUnderlying_map] at h
  exact h

/-- The ordinary coherent-nerve maps between the native objects are
adjoint exactly when the original maps of quasicategories are. -/
theorem coherentNerve_nonempty_adjunction_iff {X Y : SSet.QCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ X) :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom g)) ↔ Nonempty
      (Bicategory.Adjunction (ofHom (coherentNerveOnQCat.map f))
        (ofHom (coherentNerveOnQCat.map g))) := by
  have h := coherentNerveCosmologicalFunctor_isBiequivalence.nonempty_adjunction_iff
    (ofHom f) (ofHom g)
  change _ ↔ Nonempty (Bicategory.Adjunction
    (ofHom ((underlyingFunctor coherentNerveNativeEnrichedFunctor).map f))
    (ofHom ((underlyingFunctor coherentNerveNativeEnrichedFunctor).map g))) at h
  rw [coherentNerveEnrichedUnderlying_map, coherentNerveEnrichedUnderlying_map] at h
  exact h

-- The projection of the walking isomorphism to a point has an adjunction
-- whose unit has distinct endpoints. Lift its coherent-nerve image and
-- check both triangle identities and both prescribed image cells.
open SSet Limits in
example :
    let X : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let Y : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let f : X ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
    let N := coherentNerveCosmologicalFunctor.{0}.homotopyTwoFunctor
    let hN := coherentNerveCosmologicalFunctor_isBiequivalence.{0}
    ∃ g : Y ⟶ X, ∃ s : Bicategory.Adjunction (ofHom f) (ofHom g),
      let t := N.mapAdjunction s
      let r := hN.reflectAdjunction t
      f ≫ g ≠ 𝟙 X ∧ r = s ∧
      eqToHom (N.map_id (of X)).symm ≫ N.map₂ r.unit ≫
        eqToHom (N.map_comp (ofHom f) (ofHom g)) = t.unit ∧
      eqToHom (N.map_comp (ofHom g) (ofHom f)).symm ≫ N.map₂ r.counit ≫
        eqToHom (N.map_id (of Y)) = t.counit ∧
      leftZigzag r.unit r.counit = (λ_ (ofHom f)).hom ≫ (ρ_ (ofHom f)).inv ∧
      rightZigzag r.unit r.counit = (ρ_ (ofHom g)).hom ≫ (λ_ (ofHom g)).inv := by
  intro X Y f N hN
  have hf : IsRepresentableEquivalence f :=
    (QCat.categoricalEquivalences_iff_representable f).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hf
  let g : Y ⟶ X := e.inv
  let s : Bicategory.Adjunction (ofHom f) (ofHom g) := e.adj
  let t := N.mapAdjunction s
  let r := hN.reflectAdjunction t
  refine ⟨g, s, ?_, (hN.adjunctionEquiv (ofHom f) (ofHom g)).symm_apply_apply s,
    hN.reflectAdjunction_unit t, hN.reflectAdjunction_counit t, r.left_triangle, r.right_triangle⟩
  intro h
  let : IsSplitMono f := IsSplitMono.mk' ⟨g, h⟩
  let p := (ObjectProperty.ι Quasicategory).map f
  have hinj : Function.Injective (p.app (Opposite.op ⦋0⦌)) :=
    (mono_iff_injective _).mp inferInstance
  have he : p.app _ coherentIso.x₀ = p.app _ coherentIso.x₁ := by
    apply yonedaEquiv.symm.injective
    exact terminal.hom_ext _ _
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (hinj he))

end CompleteSegalSpaces

end

end LeanFormalizations
