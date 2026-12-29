module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Topos.Sheaf

/-!
# Factorization through the power object of a classifier

The classifier construction in Cisinski, *Higher Categories and Homotopical
Algebra*, Example 2.1.11. An object embeds into its injective power object
by classifying its diagonal. Pairing that embedding with a given map yields
a monomorphism followed by a map with the right lifting property against
all monomorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (lift fst snd lift_fst lift_snd)

universe v u

namespace LeanFormalizations.ClassifierFactorization

variable {C : Type u} [Category.{v} C]
variable (c : Subobject.Classifier C)

section

variable [HasPullbacks C]

/-- The characteristic map of the composite subobject extends the original
map into the classifier along the given monomorphism. -/
theorem comp_characteristic_pullback {A B : C} (a : A ⟶ c.Ω) (i : A ⟶ B) [Mono i] :
    i ≫ c.χ (pullback.fst a c.truth ≫ i) = a := by
  let p := pullback.fst a c.truth
  let q := pullback.snd a c.truth
  let b := c.χ (p ≫ i)
  have outer : IsPullback (p ≫ i) q b c.truth := by
    rw [c.isTerminalΩ₀.hom_ext q (c.χ₀ _)]
    exact c.isPullback (p ≫ i)
  have inner : IsPullback p q (i ≫ b) c.truth := by
    refine IsPullback.mk' (by simpa only [Category.assoc] using outer.w) ?_ ?_
    · intro T x y h₁ h₂
      exact outer.hom_ext (by rw [← Category.assoc, ← Category.assoc, h₁]) h₂
    · intro T x y h
      have w : (x ≫ i) ≫ b = y ≫ c.truth := by simpa only [Category.assoc] using h
      refine ⟨outer.lift (x ≫ i) y w, (cancel_mono i).1 ?_, outer.lift_snd _ _ _⟩
      rw [Category.assoc, outer.lift_fst]
  exact (c.uniq p inner).trans (c.uniq p (IsPullback.of_hasPullback a c.truth)).symm

/-- A subobject classifier is injective with respect to the monomorphisms. -/
theorem classifier_injective : Injective c.Ω where
  factors a i _ := ⟨c.χ (pullback.fst a c.truth ≫ i), comp_characteristic_pullback c a i⟩

end

variable [CartesianMonoidalCategory C] [MonoidalClosed C]

/-- The power object of `X` is the internal hom from `X` to the classifier. -/
abbrev power (X : C) : C := (ihom X).obj c.Ω

/-- The singleton map is the transpose of the characteristic map of the
diagonal of `X`. -/
@[expose] noncomputable def singleton (X : C) : X ⟶ power c X :=
  ((ihom.adjunction X).homEquiv X c.Ω) (c.χ (lift (𝟙 X) (𝟙 X)))

/-- The singleton map has the diagonal characteristic map as its uncurrying. -/
theorem singleton_uncurry (X : C) :
    ((ihom.adjunction X).homEquiv X c.Ω).symm (singleton c X) =
      c.χ (lift (𝟙 X) (𝟙 X)) :=
  Equiv.symm_apply_apply _ _

/-- The singleton map into the power object is a monomorphism. -/
theorem mono_singleton (X : C) : Mono (singleton c X) where
  right_cancellation {Z} a b h := by
    let δ := lift (𝟙 X) (𝟙 X)
    let χ := c.χ δ
    have heq : (X ◁ a) ≫ χ = (X ◁ b) ≫ χ := by
      change (tensorLeft X).map a ≫ c.χ (lift (𝟙 X) (𝟙 X)) =
        (tensorLeft X).map b ≫ c.χ (lift (𝟙 X) (𝟙 X))
      have hh := congrArg ((ihom.adjunction X).homEquiv Z c.Ω).symm h
      simpa only [Adjunction.homEquiv_naturality_left_symm, singleton_uncurry] using hh
    have diagonal : a ≫ δ = lift a a := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [δ]
    have product (d : Z ⟶ X) : lift a (𝟙 Z) ≫ (X ◁ d) = lift a d := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    let pb := c.isPullback δ
    have w : lift a b ≫ χ = c.χ₀ Z ≫ c.truth := by
      rw [← product b, Category.assoc, ← heq, ← Category.assoc, product a, ← diagonal,
        Category.assoc, pb.w, ← Category.assoc, c.isTerminalΩ₀.hom_ext (a ≫ c.χ₀ X) (c.χ₀ Z)]
    let t := pb.lift (lift a b) (c.χ₀ Z) w
    have ht : t ≫ δ = lift a b := pb.lift_fst _ _ _
    have ha : t = a := by simpa [δ, Category.assoc] using ht =≫ fst X X
    have hb : t = b := by simpa [δ, Category.assoc] using ht =≫ snd X X
    exact ha.symm.trans hb

/-- A power object is injective because extension into the classifier
transposes to extension into the internal hom. -/
theorem power_injective [HasPullbacks C] (X : C) : Injective (power c X) where
  factors a i _ := by
    let : Injective c.Ω := classifier_injective c
    let adj := ihom.adjunction X
    obtain ⟨b, hb⟩ := Injective.factors ((adj.homEquiv _ _).symm a) ((tensorLeft X).map i)
    refine ⟨adj.homEquiv _ _ b, (adj.homEquiv _ _).symm.injective ?_⟩
    rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    exact hb

omit [MonoidalClosed C] in
/-- A product projection away from an injective object has the right lifting
property against every monomorphism. -/
theorem snd_rlp_monomorphisms_of_injective (E Y : C) [Injective E] :
    (monomorphisms C).rlp (snd E Y) := by
  intro A B j hj
  let : Mono j := hj
  refine ⟨?_⟩
  intro a b square
  obtain ⟨e, he⟩ := Injective.factors (a ≫ fst E Y) j
  refine ⟨⟨lift e b, ?_, lift_snd _ _⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, lift_fst] using he
  · simpa only [Category.assoc, lift_snd] using square.w.symm

/-- The classifier factorization of a map uses the product of the source's
power object with the target. -/
@[expose] noncomputable def factorization [HasPullbacks C] {X Y : C} (f : X ⟶ Y) :
    MapFactorizationData (monomorphisms C) (monomorphisms C).rlp f where
  Z := power c X ⊗ Y
  i := lift (singleton c X) f
  p := snd (power c X) Y
  hi := by
    let : Mono (singleton c X) := mono_singleton c X
    exact mono_of_mono_fac (lift_fst _ _)
  hp := by
    let : Injective (power c X) := power_injective c X
    exact snd_rlp_monomorphisms_of_injective _ _
  fac := lift_snd _ _

/-- The classifier construction gives the monomorphism/mono-RLP weak
factorization system. -/
theorem weakFactorizationSystem [HasPullbacks C] (c : Subobject.Classifier C) :
    IsWeakFactorizationSystem (monomorphisms C) (monomorphisms C).rlp := by
  let : HasFactorization (monomorphisms C) (monomorphisms C).rlp :=
    ⟨fun f => ⟨factorization c f⟩⟩
  exact IsWeakFactorizationSystem.mk' _ _ fun i p hi hp => hp i hi

/-- The classifier-based weak factorization system of ordinary presheaves in
Cisinski Example 2.1.11, using the canonical presheaf of sieves. -/
theorem presheafWeakFactorizationSystem (A : Type u) [Category.{v} A] :
    IsWeakFactorizationSystem (monomorphisms (Aᵒᵖ ⥤ Type (max u v)))
      (monomorphisms (Aᵒᵖ ⥤ Type (max u v))).rlp :=
  weakFactorizationSystem (Presheaf.classifier A)

end LeanFormalizations.ClassifierFactorization
