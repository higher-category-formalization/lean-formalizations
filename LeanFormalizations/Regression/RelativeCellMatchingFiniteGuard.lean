module

import LeanFormalizations.InfinityCosmos.RelativeCellMatching
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
A finite one-cell guard in the ordinary category of types. Here the analogue of
triviality is right lifting against all monomorphisms. The negative square has
surjective component maps and stage projections, but the diagonal matching map
cannot lift the mixed point. The positive square drops a third Boolean
coordinate, giving a nonisomorphic matching map that does lift. This concerns
the pullback calculus, not the general flexible-weight theorem.
-/

open CategoryTheory Limits MorphismProperty
open LeanFormalizations.InfinityCosmos

namespace RelativeCellMatchingFiniteGuard

private abbrev Pairs := Bool × Bool
private abbrev Triples := Bool × Bool × Bool
private abbrev drop : Bool ⟶ (PUnit : Type) := TypeCat.ofHom (fun _ => PUnit.unit)
private abbrev firstB : Pairs ⟶ Bool := TypeCat.ofHom Prod.fst
private abbrev secondB : Pairs ⟶ Bool := TypeCat.ofHom Prod.snd
private abbrev diagonal : Bool ⟶ Pairs := TypeCat.ofHom (fun b => (b, b))
private abbrev first₃ : Triples ⟶ Bool := TypeCat.ofHom (fun t => t.1)
private abbrev second₃ : Triples ⟶ Bool := TypeCat.ofHom (fun t => t.2.1)
private abbrev project : Triples ⟶ Pairs := TypeCat.ofHom (fun t => (t.1, t.2.1))

private theorem identityAttachment {A B : Type} (p : A ⟶ B) :
    IsPullback p (𝟙 A) (𝟙 B) p := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨by simp, ?_, ?_⟩
  · intro _ _ h
    exact h.2
  · intro x y h
    exact ⟨y, h.symm, rfl⟩

private theorem booleanMatchingPullback : IsPullback firstB secondB drop drop := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩
  · intro _ _ h
    exact Prod.ext h.1 h.2
  · intro x y _
    exact ⟨(x, y), rfl, rfl⟩

-- Each presentation is an actual pullback with the displayed projections.
example : IsPullback diagonal (𝟙 Bool) (𝟙 Pairs) diagonal :=
  isPullback_relativeCellMatching (cCell := 𝟙 Bool)
    (identityAttachment (𝟙 Bool)) (identityAttachment drop)
    booleanMatchingPullback booleanMatchingPullback
    (by simp) rfl rfl (by simp) (by simp) rfl rfl

example : IsPullback project (𝟙 Triples) (𝟙 Pairs) project :=
  isPullback_relativeCellMatching (cCell := second₃)
    (identityAttachment first₃) (identityAttachment drop)
    booleanMatchingPullback booleanMatchingPullback
    (by simp) rfl rfl (by simp) (by simp) rfl rfl

private theorem rlpMonos_of_surjective {X Y : Type} (p : X ⟶ Y)
    (hs : Function.Surjective p) : (monomorphisms (Type 0)).rlp p := by
  classical
  intro A B i hi
  have inj := (CategoryTheory.mono_iff_injective i).mp hi
  constructor
  intro a b sq
  let d (y : B) : X :=
    if h : ∃ x : A, i x = y then a h.choose else (hs (b y)).choose
  refine CommSq.HasLift.mk' ⟨TypeCat.ofHom d, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    change d (i x) = a x
    have hx : ∃ z : A, i z = i x := ⟨x, rfl⟩
    simp only [d, dite_eq_left hx]
    exact congrArg (fun z : A => a z) (inj hx.choose_spec)
  · apply ConcreteCategory.hom_ext
    intro y
    change p (d y) = b y
    by_cases hy : ∃ z : A, i z = y
    · simp only [d, dite_eq_left hy]
      exact (types_congr_hom sq.w hy.choose).trans
        (congrArg (fun z : B => b z) hy.choose_spec)
    · simp only [d, dite_eq_right hy]
      exact (hs (b y)).choose_spec

-- The square has only drop and id as its stagewise maps. Both lift all monos.
example : (monomorphisms (Type 0)).rlp drop ∧ (monomorphisms (Type 0)).rlp (𝟙 Bool) := by
  exact ⟨rlpMonos_of_surjective drop (fun x => by cases x; exact ⟨false, rfl⟩),
    rlpMonos_of_surjective (𝟙 Bool) (fun x => ⟨x, rfl⟩)⟩

-- The mixed point is a literal obstructing lifting square for the matching map.
example : ¬ (monomorphisms (Type 0)).rlp diagonal := by
  intro h
  let i : (PEmpty : Type) ⟶ (PUnit : Type) := TypeCat.ofHom PEmpty.elim
  have hi : Mono i := (CategoryTheory.mono_iff_injective i).2 (fun x => PEmpty.elim x)
  let a : (PEmpty : Type) ⟶ Bool := TypeCat.ofHom PEmpty.elim
  let b : (PUnit : Type) ⟶ Pairs := CategoryTheory.homOfElement (false, true)
  let sq : CommSq a i diagonal b := ⟨by
    apply ConcreteCategory.hom_ext
    intro x
    exact PEmpty.elim x⟩
  obtain ⟨t⟩ := ((h i hi).sq_hasLift sq).exists_lift
  have ht : (t.l PUnit.unit, t.l PUnit.unit) = (false, true) :=
    by simpa only [types_comp_apply, diagonal, TypeCat.ofHom_apply, b,
      CategoryTheory.homOfElement] using types_congr_hom t.fac_right PUnit.unit
  exact (by decide : false ≠ true)
    ((congrArg Prod.fst ht).symm.trans (congrArg Prod.snd ht))

-- The positive matching map lifts, but cannot be passed as a tautological isomorphism.
example : (monomorphisms (Type 0)).rlp project ∧ ¬ Function.Injective project := by
  refine ⟨rlpMonos_of_surjective project ?_, ?_⟩
  · rintro ⟨x, y⟩
    exact ⟨(x, y, false), rfl⟩
  · intro hi
    have h : (false, false, false) = (false, false, true) := hi (by rfl)
    exact (by decide : false ≠ true) (congrArg (fun t : Triples => t.2.2) h)

end RelativeCellMatchingFiniteGuard

#print axioms LeanFormalizations.InfinityCosmos.isPullback_relativeCellMatching
