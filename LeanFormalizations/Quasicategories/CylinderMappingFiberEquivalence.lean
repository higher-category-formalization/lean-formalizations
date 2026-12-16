module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty

/-!
# Equivalences of strict cylinder mapping fibers

Postcomposition by a categorical equivalence induces a simplicial homotopy
equivalence on each fixed-endpoint cylinder mapping fiber. Taking equivalence
cores turns the endpoint isofibrations into Kan fibrations. Since the strict
fibers are already Kan, the comparison of Kan pullbacks applies to the
original postcomposition map.

This is the fixed-endpoint comparison used in [Directed Type Theory,
Phase II 3a I, §4][dtt-cosmos] for prescriptions such as the unit and counit
in [A2, §1][dtt-adjunction]. Riehl–Verity, [*Elements of ∞-Category Theory*,
Exercise 3.2.i(i)][elements] gives the fixed-endpoint interpretation of
homotopies between arrows.

We use Mathlib's Apache-2.0 APIs for [internal hom][mathlib-closed] by Kim Morrison,
Bhavik Mehta, Daniel Carranza and Joël Riou (copyright (c) 2020 Kim Morrison),
[cartesian tensor][mathlib-cartesian] by Kim Morrison, Simon Hudon, Adam Topaz
and Robin Carlier (copyright (c) 2019 Kim Morrison and Adam Topaz),
and [maps of pullbacks][mathlib-pullback] by Kim Morrison, Markus Himmel, Bhavik Mehta,
Andrew Yang, Emily Riehl and Calle Sönne (copyright (c) 2018 Kim Morrison).

[dtt-cosmos]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
[dtt-adjunction]: https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase2/06-adjunction/adjunction-lifts.md#L10-L30
[elements]: https://math.jhu.edu/~eriehl/elements.pdf#page=86
[mathlib-closed]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L160-L177
[mathlib-cartesian]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L293-L307
[mathlib-pullback]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L256-L270
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet CartesianMonoidalCategory

/-- The simplicial tensor square of a quasicategory is a quasicategory. -/
theorem quasicategory_tensorSquare (X : SSet.{u}) [X.Quasicategory] :
    (X ⊗ X).Quasicategory := by
  refine ⟨fun _ _ f h₀ hₙ ↦ ?_⟩
  obtain ⟨a, ha⟩ := Quasicategory.hornFilling h₀ hₙ (f ≫ fst X X)
  obtain ⟨b, hb⟩ := Quasicategory.hornFilling h₀ hₙ (f ≫ snd X X)
  refine ⟨CartesianMonoidalCategory.lift a b, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, lift_fst] using ha
  · simpa only [Category.assoc, lift_snd] using hb

/-- Simultaneous evaluation at the two arrow endpoints commutes with postcomposition. -/
theorem arrowEndpoints_postcomp {X Y : SSet.{u}} (m : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map m ≫ arrowEndpoints Y = arrowEndpoints X ≫ (m ⊗ₘ m) := by
  have hu : uncurry ((ihom (Δ[1] : SSet.{u})).map m) = (ihom.ev Δ[1]).app X ≫ m := by
    simpa only [Category.id_comp, uncurry_id_eq_ev] using
      uncurry_natural_right (𝟙 ((ihom (Δ[1] : SSet.{u})).obj X)) m
  have he (i : Fin 2) : (ihom (Δ[1] : SSet.{u})).map m ≫ arrowEndpoint Y i =
      arrowEndpoint X i ≫ m := by
    rw [← curry_uncurry ((ihom (Δ[1] : SSet.{u})).map m), curry_arrowEndpoint, hu,
      arrowEndpoint, Category.assoc]
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, arrowEndpoints, lift_fst, lift_fst_assoc, tensorHom_fst] using he 0
  · simpa only [Category.assoc, arrowEndpoints, lift_snd, lift_snd_assoc, tensorHom_snd] using he 1

/-- The actual cylinder fiber map postcomposes the first pullback projection. -/
theorem cylinderMappingFiberMap_comp_fst {X Y : SSet.{u}} (m : X ⟶ Y)
    (x y : X _⦋0⦌) :
    cylinderMappingFiberMap m x y ≫ pullback.fst _ _ =
      pullback.fst (arrowEndpoints X)
        (SSet.const (Y := X ⊗ X) (x, y) : Δ[0] ⟶ X ⊗ X) ≫ (ihom (Δ[1] : SSet.{u})).map m := by
  apply MonoidalClosed.uncurry_injective
  have h := cylinderMappingFiberMap_homEquiv m x y (𝟙 (cylinderMappingFiber x y))
  simp only [cylinderMappingFiberHomEquiv_uncurry, Category.id_comp] at h
  exact h.trans (uncurry_natural_right _ m).symm

private theorem equivalenceCore_inclusion_isIso_of_kanComplex (X : SSet.{u}) [X.KanComplex] :
    IsIso (equivalenceCore X).ι := by
  let : IsSplitEpi (equivalenceCore X).ι := IsSplitEpi.mk' ⟨
    (equivalenceCoreLiftEquiv X X).symm (𝟙 X), (equivalenceCoreLiftEquiv X X).apply_symm_apply _⟩
  exact isIso_of_mono_of_isSplitEpi _

private theorem coreMap_square {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : X ⟶ Z}
    {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d) :
    equivalenceCoreFunctor.map a ≫ equivalenceCoreFunctor.map b =
      equivalenceCoreFunctor.map c ≫ equivalenceCoreFunctor.map d := by
  simpa only [Functor.map_comp] using congrArg equivalenceCoreFunctor.map h

set_option backward.isDefEq.respectTransparency false in
/-- A categorical equivalence induces a simplicial homotopy equivalence on the
actual strict cylinder mapping fibers over a pair of vertices and its image. -/
theorem hasSimplicialHomotopyInverse_cylinderMappingFiberMap {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (m : X ⟶ Y) (hm : categoricalEquivalences m)
    (x y : X _⦋0⦌) : HasSimplicialHomotopyInverse (cylinderMappingFiberMap m x y) := by
  let x' := m.app (op ⦋0⦌) x
  let y' := m.app (op ⦋0⦌) y
  let T := (Δ[0] : SSet.{u})
  let p := arrowEndpoints X
  let p' := arrowEndpoints Y
  let t : T ⟶ X ⊗ X := SSet.const (x, y)
  let t' : T ⟶ Y ⊗ Y := SSet.const (x', y')
  let a := (ihom (Δ[1] : SSet.{u})).map m
  let z := m ⊗ₘ m
  let f := cylinderMappingFiberMap m x y
  have ha : a ≫ p' = p ≫ z := arrowEndpoints_postcomp m
  have ht : 𝟙 T ≫ t' = t ≫ z := by
    change 𝟙 T ≫ t' = SSet.const (x, y) ≫ z
    rw [Category.id_comp, SSet.const_comp]
    rfl
  have hf₁ : f ≫ pullback.fst p' t' = pullback.fst p t ≫ a :=
    cylinderMappingFiberMap_comp_fst m x y
  have hf₂ : f ≫ pullback.snd p' t' = pullback.snd p t ≫ 𝟙 T :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let : T.KanComplex := kanComplex_standardPoint
  let : (X ⊗ X).Quasicategory := quasicategory_tensorSquare X
  let : (Y ⊗ Y).Quasicategory := quasicategory_tensorSquare Y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  let I := equivalenceCoreFunctor.{u}
  let : (I.obj T).KanComplex := kanComplex_equivalenceCore T
  let : (I.obj ((ihom (Δ[1] : SSet.{u})).obj X)).KanComplex := kanComplex_equivalenceCore _
  let : (I.obj ((ihom (Δ[1] : SSet.{u})).obj Y)).KanComplex := kanComplex_equivalenceCore _
  let : (I.obj (X ⊗ X)).KanComplex := kanComplex_equivalenceCore _
  let : (I.obj (Y ⊗ Y)).KanComplex := kanComplex_equivalenceCore _
  let hp := quasicategoryIsofibrations_arrowEndpoints X
  let hp' := quasicategoryIsofibrations_arrowEndpoints Y
  let : Fibration (I.map p) := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p hp
  let : Fibration (I.map p') := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations p' hp'
  let s : IsPullback (I.map (pullback.fst p t)) (I.map (pullback.snd p t)) (I.map p) (I.map t) :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
      (IsPullback.of_hasPullback p t).flip hp).flip
  let s' : IsPullback (I.map (pullback.fst p' t')) (I.map (pullback.snd p' t')) (I.map p') (I.map t') :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
      (IsPullback.of_hasPullback p' t').flip hp').flip
  let g := pullback.map (I.map p) (I.map t) (I.map p') (I.map t')
    (I.map a) (I.map (𝟙 T)) (I.map z) (coreMap_square ha.symm) (coreMap_square ht.symm)
  have hg : HasSimplicialHomotopyInverse g :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
      (I.map (𝟙 T)) (I.map a) (I.map z) (coreMap_square ht) (coreMap_square ha)
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
        (categoricalEquivalences.of_isIso (𝟙 T)))
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.ihom_map Δ[1]))
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.tensorHom hm))
  have hw : I.map f ≫ s'.isoPullback.hom = s.isoPullback.hom ≫ g := by
    apply pullback.hom_ext
    · simp only [Category.assoc, g, pullback.map, pullback.lift_fst]
      rw [s'.isoPullback_hom_fst, s.isoPullback_hom_fst_assoc]
      exact coreMap_square hf₁
    · simp only [Category.assoc, g, pullback.map, pullback.lift_snd]
      rw [s'.isoPullback_hom_snd, s.isoPullback_hom_snd_assoc]
      exact coreMap_square hf₂
  let : (pullback (I.map p) (I.map t)).KanComplex :=
    haveI := kanFibration_pullback_snd (I.map p) (I.map t)
    isFibrant_of_fibration (pullback.snd (I.map p) (I.map t))
  let : (pullback (I.map p') (I.map t')).KanComplex :=
    haveI := kanFibration_pullback_snd (I.map p') (I.map t')
    isFibrant_of_fibration (pullback.snd (I.map p') (I.map t'))
  let : (I.obj (cylinderMappingFiber x y)).KanComplex := kanComplex_equivalenceCore _
  let : (I.obj (cylinderMappingFiber x' y')).KanComplex := kanComplex_equivalenceCore _
  have hcore : HasSimplicialHomotopyInverse (I.map f) :=
    hasSimplicialHomotopyInverse_of_iso_square g (I.map f) s.isoPullback.inv s'.isoPullback.inv
      (by
        symm
        rw [s'.isoPullback.eq_comp_inv, Category.assoc, s.isoPullback.inv_comp_eq, hw]) hg
  let : IsIso (equivalenceCore (cylinderMappingFiber x y)).ι :=
    equivalenceCore_inclusion_isIso_of_kanComplex _
  let : IsIso (equivalenceCore (cylinderMappingFiber x' y')).ι :=
    equivalenceCore_inclusion_isIso_of_kanComplex _
  exact hasSimplicialHomotopyInverse_of_iso_square (I.map f) f
    (equivalenceCore (cylinderMappingFiber x y)).ι (equivalenceCore (cylinderMappingFiber x' y')).ι
    (equivalenceCoreMap_ι f) hcore

end LeanFormalizations.Quasicategories
