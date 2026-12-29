module

import LeanFormalizations.Quasicategories.TrivialFibrationExtension
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.TrivialFibrationExtensionTests

open SSet

-- Both distinct endpoint inclusions and the two-vertex boundary are tested
-- against original lifting maps. There is no replacement of the base arrow.
example {X : SSet.{u}} (p : X ⟶ (Δ[0] : SSet.{u}))
    (hp : (monomorphisms SSet.{u}).rlp p) (i : Fin 2) :
    ∃ (X' : SSet.{u}) (u : X ⟶ X') (q : X' ⟶ Δ[1]),
      (monomorphisms SSet.{u}).rlp q ∧ IsPullback u p q (stdSimplex.δ i) := by
  let : Mono (stdSimplex.δ.{u} i) := stdSimplex.isTerminalObj₀.mono_from _
  exact exists_simplicial_rlp_extension_of_mono p (stdSimplex.δ i) hp

example {X : SSet.{u}} (p : X ⟶ (∂Δ[1] : SSet.{u}))
    (hp : (monomorphisms SSet.{u}).rlp p) :
    ∃ (X' : SSet.{u}) (u : X ⟶ X') (q : X' ⟶ Δ[1]),
      (monomorphisms SSet.{u}).rlp q ∧ IsPullback u p q ∂Δ[1].ι :=
  exists_simplicial_rlp_extension_of_mono p ∂Δ[1].ι hp

example : ∃ (X' : SSet.{u}) (u : (∂Δ[1] : SSet.{u}) ⟶ X') (q : X' ⟶ Δ[1]),
    (monomorphisms SSet.{u}).rlp q ∧ IsPullback u (𝟙 (∂Δ[1] : SSet.{u})) q ∂Δ[1].ι :=
  exists_simplicial_rlp_extension_of_mono (𝟙 (∂Δ[1] : SSet.{u})) ∂Δ[1].ι
    (rlp_of_isIso _ _)

-- Removing the mono hypothesis genuinely fails in Type, even for a map
-- with the lifting property against all monos. Its two fibers differ in size.
private def foldBase : Bool ⟶ PUnit := TypeCat.ofHom (fun _ ↦ PUnit.unit)
private def pFold : Option Bool ⟶ Bool := TypeCat.ofHom Option.isSome

private theorem rlp_of_surjective {X Y : Type} (p : X ⟶ Y)
    (hs : Function.Surjective p) : (monomorphisms (Type 0)).rlp p := by
  classical
  intro A B j hj
  have hj' := (CategoryTheory.mono_iff_injective j).1 hj
  constructor
  intro a b sq
  let d : B → X := fun z ↦ if h : ∃ x, j x = z then a h.choose else (hs (b z)).choose
  refine CommSq.HasLift.mk' ⟨TypeCat.ofHom d, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    change d (j x) = a x
    have hh : ∃ z, j z = j x := ⟨x, rfl⟩
    change (if h : ∃ z, j z = j x then a h.choose else (hs (b (j x))).choose) = a x
    rw [dite_eq_left hh]
    exact congrArg (fun z ↦ a z) (hj' hh.choose_spec)
  · apply ConcreteCategory.hom_ext
    intro z
    change p (d z) = b z
    dsimp only [d]
    split_ifs with h
    · have hw := ConcreteCategory.congr_hom sq.w h.choose
      change p (a h.choose) = b (j h.choose) at hw
      rw [hw, h.choose_spec]
    · exact (hs (b z)).choose_spec

example : (monomorphisms (Type 0)).rlp pFold := by
  apply rlp_of_surjective
  intro b
  cases b
  · exact ⟨none, rfl⟩
  · exact ⟨some false, rfl⟩

-- Any hypothetical pullback along foldBase would force the two "true"
-- labels to have the same value in the upper object, and then be equal.
example : ¬ ∃ (Z : Type) (u : Option Bool ⟶ Z) (q : Z ⟶ PUnit),
    IsPullback u pFold q foldBase := by
  rintro ⟨Z, u, q, pb⟩
  let e0 : PUnit ⟶ Option Bool := CategoryTheory.homOfElement (some false)
  let e1 : PUnit ⟶ Option Bool := CategoryTheory.homOfElement (some true)
  let z : PUnit ⟶ Bool := CategoryTheory.homOfElement false
  have sq0 : (e0 ≫ u) ≫ q = z ≫ foldBase := by
    apply ConcreteCategory.hom_ext; intro t; exact Subsingleton.elim _ _
  have sq1 : (e1 ≫ u) ≫ q = z ≫ foldBase := by
    apply ConcreteCategory.hom_ext; intro t; exact Subsingleton.elim _ _
  let k0 := pb.lift (e0 ≫ u) z sq0
  let k1 := pb.lift (e1 ≫ u) z sq1
  have hk0 : k0 PUnit.unit = none := by
    have h := ConcreteCategory.congr_hom (pb.lift_snd (e0 ≫ u) z sq0) PUnit.unit
    change (k0 PUnit.unit).isSome = false at h
    cases h0 : k0 PUnit.unit with
    | none => rfl
    | some b =>
      rw [h0] at h
      change true = false at h
      cases h
  have hk1 : k1 PUnit.unit = none := by
    have h := ConcreteCategory.congr_hom (pb.lift_snd (e1 ≫ u) z sq1) PUnit.unit
    change (k1 PUnit.unit).isSome = false at h
    cases h1 : k1 PUnit.unit with
    | none => rfl
    | some b =>
      rw [h1] at h
      change true = false at h
      cases h
  have h0 := ConcreteCategory.congr_hom (pb.lift_fst (e0 ≫ u) z sq0) PUnit.unit
  have h1 := ConcreteCategory.congr_hom (pb.lift_fst (e1 ≫ u) z sq1) PUnit.unit
  change u (k0 PUnit.unit) = u (some false) at h0
  change u (k1 PUnit.unit) = u (some true) at h1
  rw [hk0] at h0
  rw [hk1] at h1
  have hu : e0 ≫ u = e1 ≫ u := by
    apply ConcreteCategory.hom_ext; intro t
    exact h0.symm.trans h1
  have hp : e0 ≫ pFold = e1 ≫ pFold := by
    apply ConcreteCategory.hom_ext; intro t; rfl
  have he := ConcreteCategory.congr_hom (pb.hom_ext hu hp) PUnit.unit
  change (some false : Option Bool) = some true at he
  cases he

#print axioms exists_rlp_monomorphisms_extension_of_mono
#print axioms exists_trivialFibrations_extension_of_mono
#print axioms exists_presheaf_trivialFibrations_extension_of_mono
#print axioms exists_simplicial_rlp_extension_of_mono

end LeanFormalizations.Quasicategories.TrivialFibrationExtensionTests
