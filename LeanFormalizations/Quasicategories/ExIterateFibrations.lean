module

public import LeanFormalizations.Quasicategories.ExInfinity
public import LeanFormalizations.Quasicategories.KanQuillenSliceModel
import LeanFormalizations.Quasicategories.SubdivisionAnodyne
import LeanFormalizations.Quasicategories.SubdivisionHorn

/-! Cisinski 3.1.22. Finite extension iterates preserve Kan and trivial
fibrations. The extension sequence has the prescribed last-vertex transitions
and colimit, with a trivial cofibration from its zeroth stage. -/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- Each finite extension iterate preserves Kan fibrations. -/
theorem exIterate_preserves_fibration (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y)
    [Fibration p] : Fibration ((exIterate n).map p) := by
  induction n with
  | zero => exact inferInstanceAs (Fibration p)
  | succ n ih =>
    let : Fibration ((exIterate n).map p) := ih
    exact fibration_ex_map ((exIterate n).map p)

/-- Each finite extension iterate preserves trivial Kan fibrations. -/
theorem exIterate_preserves_trivial_fibration (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : (monomorphisms SSet.{u}).rlp p) :
    (monomorphisms SSet.{u}).rlp ((exIterate n).map p) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    change (monomorphisms SSet.{u}).rlp (SSet.ex.map ((exIterate n).map p))
    rw [SSet.rlp_monomorphisms]
    intro A B j hj
    obtain ⟨m⟩ := hj
    apply (SSet.sdExAdjunction.hasLiftingProperty_iff _ ((exIterate n).map p)).mp
    have hm : Mono (SSet.sd.map (SSet.boundary.{u} m).ι) :=
      mono_of_mono_fac (sdBoundaryIso_hom_ι.{u} m).symm
    exact ih _ ((MorphismProperty.monomorphisms.iff _).mpr hm)

/-- The clauses of Cisinski 3.1.22 for the actual extension sequence in the
Kan–Quillen model, including the last-vertex transitions and the canonical
trivial cofibration from the zeroth stage. -/
theorem exSequence_spec :
    letI : ModelCategory SSet.{u} := KanQuillen.model
    (exSequence.{u}.obj 0 = 𝟭 (SSet.{u})) ∧
      (∀ n : ℕ, exSequence.{u}.obj (n + 1) = exSequence.obj n ⋙ SSet.ex) ∧
      (∀ (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y),
        Fibration p → Fibration ((exSequence.obj n).map p)) ∧
      (∀ (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y),
        trivialFibrations SSet.{u} p → trivialFibrations SSet.{u} ((exSequence.obj n).map p)) ∧
      (∀ (n : ℕ) (X : SSet.{u}), (exSequence.map (homOfLE (Nat.le_succ n))).app X =
        SSet.sdExAdjunction.homEquiv _ _ (sdLastVertex.app ((exSequence.obj n).obj X))) ∧
      (exInfinity.{u} = colimit exSequence.{u}) ∧
      (∀ X : SSet.{u}, Nonempty (IsColimit (exInfinityCocone X)) ∧
        (∀ n : ℕ, (exInfinityCocone X).ι.app n = (exInfinityι n).app X)) ∧
      (∀ X : SSet.{u}, (exInfinityCocone X).ι.app 0 = exInfinityUnit.app X ∧
        trivialCofibrations SSet.{u} ((exInfinityCocone X).ι.app 0)) := by
  let _ : ModelCategory SSet.{u} := KanQuillen.model
  refine ⟨rfl, fun _ ↦ rfl, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro n X Y p hp
    let _ : Fibration p := hp
    exact exIterate_preserves_fibration n p
  · intro n X Y p hp
    have ht : trivialFibrations SSet.{u} = (monomorphisms SSet.{u}).rlp := by
      rw [← cofibrations_rlp, KanQuillen.model_spec.1]
    rw [ht] at hp ⊢
    exact exIterate_preserves_trivial_fibration n p hp
  · intro n X
    exact exSequence_map_succ_app n X
  · intro X
    exact ⟨⟨exInfinityIsColimit X⟩, fun _ ↦ rfl⟩
  · intro X
    refine ⟨rfl, ?_⟩
    rw [KanQuillen.model_spec.2.2.1]
    exact anodyneExtensions_exInfinityUnit X

end LeanFormalizations.Quasicategories
