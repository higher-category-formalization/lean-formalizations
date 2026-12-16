module

public import LeanFormalizations.Quasicategories.FilteredQuasicategoryColimits
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Changing the universes of filtered diagrams

For HTT 5.3.1.19 the index category and the carrier of the bound must
both fit in the universe of the simplicial sets. The horn comparisons
below do not require such a bound. The lift is cartesian monoidal and
preserves Kan hom objects when changing the base of an enrichment.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v w t

namespace LeanFormalizations.Quasicategories

/-- The strict colimit theorem with a regular bound presented in a different
universe. Only its carrier needs to be small in the target universe. -/
theorem isKappaFiltered_of_smallCardinalFiltered_isColimit
    {J : Type w} [Category.{t} J] [EssentiallySmall.{u} J]
    {F : J ⥤ SSet.{u}} {c : Cocone F} {κ : Cardinal.{v}}
    [Small.{u} κ.out] [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    (hc : IsColimit c) (hF : ∀ j, IsKappaFiltered (F.obj j) κ) : IsKappaFiltered c.pt κ := by
  let μ := Cardinal.mk (Shrink.{u} κ.out)
  have bound : Cardinal.lift.{v} μ = Cardinal.lift.{u} κ := by
    dsimp only [μ]
    rw [Cardinal.lift_mk_shrink', Cardinal.mk_out]
  have : Fact μ.IsRegular := ⟨Cardinal.isRegular_lift_iff.mp
    (bound.symm ▸ (Fact.out : κ.IsRegular).lift : (Cardinal.lift.{v} μ).IsRegular)⟩
  have : IsCardinalFiltered J μ := by
    constructor
    intro A _ G hA
    rw [← hasCardinalLT_lift_iff.{_, _, v}, bound, hasCardinalLT_lift_iff] at hA
    exact ⟨IsCardinalFiltered.cocone G hA⟩
  have changeBound (C : SSet.{u}) : IsKappaFiltered C μ ↔ IsKappaFiltered C κ := by
    rw [← isKappaFiltered_lift_iff.{u, u, v} C μ, bound, isKappaFiltered_lift_iff]
  exact (changeBound _).mp
    (isKappaFiltered_of_cardinalFiltered_isColimit hc (fun j ↦ (changeBound _).mpr (hF j)))

/-- Universe lifting is fully faithful on simplicial maps. -/
def fullyFaithfulSSetULift : (SSet.uliftFunctor.{v, u}).FullyFaithful :=
  fullyFaithfulULiftFunctor.whiskeringRight _

/-- The standard simplex lifts by removing one of the two universe wrappers. -/
def uliftStdIso (d : SimplexCategory) :
    (SSet.uliftFunctor.{v, u}).obj (SSet.stdSimplex.obj d) ≅ SSet.stdSimplex.obj d :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ULift.up x.down.down
      invFun := fun x ↦ ULift.up (ULift.up x.down)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

/-- The same change of universe on horns, preserving the missing face. -/
def uliftHornIso (n : ℕ) (i : Fin (n + 1)) :
    (SSet.uliftFunctor.{v, u}).obj (Λ[n, i] : SSet.{u}) ≅ (Λ[n, i] : SSet.{max u v}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val.down, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨ULift.up x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

theorem uliftHornIso_ι (n : ℕ) (i : Fin (n + 1)) :
    (uliftHornIso.{u, v} n i).hom ≫ Λ[n, i].ι =
      (SSet.uliftFunctor.{v, u}).map Λ[n, i].ι ≫ (uliftStdIso ⦋n⦌).hom := rfl

/-- The simplicial universe lift preserves the chosen cartesian tensor. -/
noncomputable instance simplicialULiftMonoidal : (SSet.uliftFunctor.{v, u}).Monoidal := by
  letI : PreservesFiniteProducts (SSet.uliftFunctor.{v, u}) := by
    unfold SSet.uliftFunctor
    infer_instance
  exact Functor.Monoidal.ofChosenFiniteProducts _

private theorem uliftHornFilling_iff (X : SSet.{u}) (n : ℕ) (i : Fin (n + 1)) :
    (∀ f : (Λ[n, i] : SSet.{max u v}) ⟶ (SSet.uliftFunctor.{v, u}).obj X,
      ∃ g : Δ[n] ⟶ (SSet.uliftFunctor.{v, u}).obj X, f = Λ[n, i].ι ≫ g) ↔
    (∀ f : (Λ[n, i] : SSet.{u}) ⟶ X, ∃ g : Δ[n] ⟶ X, f = Λ[n, i].ι ≫ g) := by
  let ff := fullyFaithfulSSetULift.{u, v}
  let a := uliftHornIso.{u, v} n i
  let b := uliftStdIso.{u, v} ⦋n⦌
  constructor
  · intro h f
    obtain ⟨g, hg⟩ := h (a.inv ≫ (SSet.uliftFunctor.{v, u}).map f)
    refine ⟨ff.preimage (b.hom ≫ g), ff.map_injective ?_⟩
    rw [Functor.map_comp, ff.map_preimage, ← Category.assoc, ← uliftHornIso_ι,
      Category.assoc, ← hg, Iso.hom_inv_id_assoc]
  · intro h f
    obtain ⟨g, hg⟩ := h (ff.preimage (a.hom ≫ f))
    refine ⟨b.inv ≫ (SSet.uliftFunctor.{v, u}).map g, ?_⟩
    apply (cancel_epi a.hom).mp
    rw [← ff.map_preimage (a.hom ≫ f), hg, Functor.map_comp, ← Category.assoc,
      uliftHornIso_ι, Category.assoc, Iso.hom_inv_id_assoc]

/-- Inner horns in either universe give exactly the same filling problems. -/
theorem quasicategory_ulift_iff (X : SSet.{u}) :
    ((SSet.uliftFunctor.{v, u}).obj X).Quasicategory ↔ X.Quasicategory := by
  constructor
  · intro h
    exact ⟨fun {n i} f hi hi' ↦
      (uliftHornFilling_iff.{u, v} X (n + 2) i).mp (fun g ↦ h.hornFilling' g hi hi') f⟩
  · intro h
    exact ⟨fun {n i} f hi hi' ↦
      (uliftHornFilling_iff.{u, v} X (n + 2) i).mpr (fun g ↦ h.hornFilling' g hi hi') f⟩

open SSet.modelCategoryQuillen HomotopicalAlgebra in
private theorem kanComplex_iff_hornFilling (X : SSet.{u}) : X.KanComplex ↔
    ∀ (n : ℕ) (i : Fin (n + 2)) (f : (Λ[n + 1, i] : SSet.{u}) ⟶ X),
      ∃ g : Δ[n + 1] ⟶ X, f = Λ[n + 1, i].ι ≫ g := by
  refine ⟨fun _ _ _ f ↦ SSet.KanComplex.hornFilling f,
    fun h ↦ (isFibrant_iff _).2 ⟨?_⟩⟩
  rw [fibrations_eq]
  intro _ _ _ hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {f _} _ ↦ ?_⟩
  obtain ⟨g, hg⟩ := h n i f
  exact ⟨⟨{ l := g, fac_left := hg.symm, fac_right := by subsingleton }⟩⟩

/-- Lifting a simplicial set preserves and reflects filling all horns. -/
theorem kanComplex_ulift_iff (X : SSet.{u}) :
    ((SSet.uliftFunctor.{v, u}).obj X).KanComplex ↔ X.KanComplex := by
  rw [kanComplex_iff_hornFilling, kanComplex_iff_hornFilling]
  exact forall_congr' fun n ↦ forall_congr' fun i ↦ uliftHornFilling_iff.{u, v} X (n + 1) i

instance kanComplex_ulift (X : SSet.{u}) [X.KanComplex] :
    ((SSet.uliftFunctor.{v, u}).obj X).KanComplex :=
  (kanComplex_ulift_iff X).mpr inferInstance

theorem nonDegenerate_ulift_iff (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    ULift.up x ∈ ((SSet.uliftFunctor.{v, u}).obj X).nonDegenerate n ↔ x ∈ X.nonDegenerate n := by
  change (ULift.up x : ((SSet.uliftFunctor.{v, u}).obj X) _⦋n⦌) ∉
    ((SSet.uliftFunctor.{v, u}).obj X).degenerate n ↔ x ∉ X.degenerate n
  apply not_congr
  constructor
  · rintro ⟨m, hm, f, y, hy⟩
    exact ⟨m, hm, f, y.down, congrArg ULift.down hy⟩
  · rintro ⟨m, hm, f, y, hy⟩
    exact ⟨m, hm, f, ULift.up y, congrArg ULift.up hy⟩

/-- Lifting changes neither the dimension nor degeneracy of a simplex. -/
def uliftNonDegenerateEquiv (X : SSet.{u}) : ((SSet.uliftFunctor.{v, u}).obj X).N ≃ X.N where
  toFun x := SSet.N.mk x.simplex.down
    ((nonDegenerate_ulift_iff.{u, v} X _).mp x.nonDegenerate)
  invFun x := SSet.N.mk (ULift.up x.simplex)
    ((nonDegenerate_ulift_iff.{u, v} X _).mpr x.nonDegenerate)
  left_inv _ := rfl
  right_inv _ := rfl

theorem isKappaSmall_ulift_iff (X : SSet.{u}) (κ : Cardinal.{w}) :
    IsKappaSmall ((SSet.uliftFunctor.{v, u}).obj X) κ ↔ IsKappaSmall X κ :=
  hasCardinalLT_iff_of_equiv (uliftNonDegenerateEquiv X) κ

/-- Lift a right fibration without changing the index of any horn. -/
theorem rightFibrations_ulift {X Y : SSet.{u}} {p : X ⟶ Y} (hp : rightFibrations p) :
    rightFibrations ((SSet.uliftFunctor.{v, u}).map p) := by
  rintro _ _ _ @⟨n, i, hi⟩
  let a := uliftHornIso.{u, v} (n + 1) i
  let b := uliftStdIso.{u, v} ⦋n + 1⦌
  let ff := fullyFaithfulSSetULift.{u, v}
  let j := (SSet.horn.{u} (n + 1) i).ι
  let e : Arrow.mk ((SSet.uliftFunctor.{v, u}).map j) ≅ Arrow.mk Λ[n + 1, i].ι :=
    Arrow.isoMk a b (uliftHornIso_ι (n + 1) i).symm
  apply (HasLiftingProperty.iff_of_arrow_iso_left e _).mp
  refine ⟨fun {f g} sq ↦ ?_⟩
  have down : CommSq (ff.preimage f) j p (ff.preimage g) := by
    constructor
    apply ff.map_injective
    rw [Functor.map_comp, Functor.map_comp, ff.map_preimage, ff.map_preimage, sq.w]
  obtain ⟨l⟩ := ((hp _ (rightHornInclusions.intro i hi)).sq_hasLift down).exists_lift
  refine CommSq.HasLift.mk' ⟨(SSet.uliftFunctor.{v, u}).map l.l, ?_, ?_⟩
  · rw [← Functor.map_comp, l.fac_left, ff.map_preimage]
  · rw [← Functor.map_comp, l.fac_right, ff.map_preimage]

end LeanFormalizations.Quasicategories
