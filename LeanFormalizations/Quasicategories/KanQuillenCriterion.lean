module

public import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
public import LeanFormalizations.Quasicategories.ExInfinityFibrant
import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.ExInfinityUnitMonomorphism
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.SubdivisionAnodyne
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import Mathlib.CategoryTheory.MorphismProperty.RetractArgument

/-!
# The Kan–Quillen criteria for fibrations and anodyne extensions

The actual Ex∞ functor preserves Kan fibrations and their strict vertex
fibers. Its unit is inverted by Kan replacement. These facts reduce the
trivial-fibration criterion over an arbitrary base to Kan complexes and
identify the anodyne extensions with the monomorphisms inverted by Kan
replacement. See [Kerodon, §3.3.7](https://kerodon.net/tag/00ZM).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem fibration_exIterate_map (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    Fibration ((exIterate n).map p) := by
  induction n with
  | zero => exact inferInstanceAs (Fibration p)
  | succ n ih =>
    let : Fibration ((exIterate n).map p) := ih
    exact fibration_ex_map ((exIterate n).map p)

/-- The sequential extension of a Kan fibration is a Kan fibration. -/
theorem fibration_exInfinity_map {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    Fibration (exInfinity.map p) :=
  SSet.fibration_of_isColimit_of_filtered (exSequence.flip.map p)
    (exInfinityIsColimit X) (exInfinityIsColimit Y) (exInfinity.map p)
    (fun n ↦ ((exInfinityι n).naturality p).symm) (fun n ↦ fibration_exIterate_map n p)

/-- The actual sequential extension preserves and reflects inversion in Kan replacement. -/
theorem isIso_toKanHomotopyCategory_map_exInfinity_map_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (toKanHomotopyCategory.map (exInfinity.map f)) ↔
      IsIso (toKanHomotopyCategory.map f) := by
  let K := toKanHomotopyCategory.{u}
  have hX := isIso_toKanHomotopyCategory_map_exInfinityUnit X
  have hY := isIso_toKanHomotopyCategory_map_exInfinityUnit Y
  have sq := congrArg K.map (exInfinityUnit.naturality f)
  simp only [Functor.map_comp, Functor.id_map] at sq
  rw [← isIso_comp_left_iff (K.map (exInfinityUnit.app X)), ← sq, isIso_comp_right_iff]

private theorem rlp_monomorphisms_of_fibration_of_kan_invertible {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (p : X ⟶ Y) [Fibration p]
    (hp : IsIso (toKanHomotopyCategory.map p)) : (monomorphisms SSet.{u}).rlp p := by
  obtain ⟨s, ⟨H⟩, ⟨K⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan p).1 hp
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse p s H K

/-- A Kan fibration inverted by Kan replacement lifts against all monomorphisms. -/
theorem rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] (hp : IsIso (toKanHomotopyCategory.map p)) :
    (monomorphisms SSet.{u}).rlp p := by
  have hRight : rightFibrations p := by
    have h := (HomotopicalAlgebra.fibration_iff p).1 (inferInstance : Fibration p)
    rw [kanFibrations_eq_left_inf_right] at h
    exact h.2
  let F := exInfinity.{u}
  have (T : SSet.{u}) : (F.obj T).KanComplex := kanComplex_exInfinity T
  let : Fibration (F.map p) := fibration_exInfinity_map p
  have hTrivial : (monomorphisms SSet.{u}).rlp (F.map p) :=
    rlp_monomorphisms_of_fibration_of_kan_invertible _
      ((isIso_toKanHomotopyCategory_map_exInfinity_map_iff p).2 hp)
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers p hRight
  intro v
  let f := pullback.snd p v
  have pb := (IsPullback.of_hasPullback p v).map F
  have ht : (monomorphisms SSet.{u}).rlp (F.map f) :=
    (monomorphisms SSet.{u}).rlp.of_isPullback pb hTrivial
  have inv : IsIso (toKanHomotopyCategory.map (F.map f)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ ht)
  let : Fibration f := kanFibration_pullback_snd p v
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (pullback p v).KanComplex := isFibrant_of_fibration f
  have hr : (monomorphisms SSet.{u}).rlp f :=
    rlp_monomorphisms_of_fibration_of_kan_invertible f
      ((isIso_toKanHomotopyCategory_map_exInfinity_map_iff f).1 inv)
  let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from (pullback p v) = f ≫ e.hom from terminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hr (MorphismProperty.of_isIso _ _)

/-- A Kan fibration is trivial exactly when Kan replacement inverts it. -/
theorem rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration
    {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    (monomorphisms SSet.{u}).rlp p ↔ IsIso (toKanHomotopyCategory.map p) :=
  ⟨fun h ↦ isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms h),
    rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map p⟩

/-- A monomorphism of simplicial sets inverted by Kan replacement is anodyne. -/
theorem anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map
    {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] (hf : IsIso (toKanHomotopyCategory.map f)) :
    SSet.anodyneExtensions f := by
  let A := MorphismProperty.factorizationData SSet.modelCategoryQuillen.J.rlp.llp
    SSet.modelCategoryQuillen.J.rlp f
  have hi : SSet.anodyneExtensions A.i :=
    (SSet.anodyneExtensions_eq_llp_rlp).symm ▸ A.hi
  let G := toKanHomotopyCategory.{u}
  have : IsIso (G.map A.i) := isIso_toKanHomotopyCategory_map_of_anodyneExtensions hi
  have comp : IsIso (G.map A.i ≫ G.map A.p) := by
    rw [← Functor.map_comp, A.fac]
    exact hf
  have hp : IsIso (G.map A.p) := (isIso_comp_left_iff (G.map A.i) (G.map A.p)).1 comp
  let : Fibration A.p := (SSet.modelCategoryQuillen.fibration_iff _).2 A.hp
  have hLift : HasLiftingProperty f A.p :=
    rlp_monomorphisms_of_fibration_of_isIso_toKanHomotopyCategory_map A.p hp f
      (monomorphisms.infer_property _)
  exact MorphismProperty.of_retract (RetractArrow.ofLeftLiftingProperty A.fac) hi

/-- Anodyne extensions are the monomorphisms inverted by Kan replacement. -/
theorem anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map
    {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.anodyneExtensions f ↔ Mono f ∧ IsIso (toKanHomotopyCategory.map f) := by
  have hmono : SSet.anodyneExtensions.{u} ≤ monomorphisms SSet.{u} := by
    rw [SSet.anodyneExtensions_eq_llp_rlp, ← SSet.boundary_rlp_llp_eq_monomorphisms,
      ← SSet.rlp_monomorphisms]
    exact antitone_llp (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms)
  refine ⟨fun h ↦ ⟨hmono f h, isIso_toKanHomotopyCategory_map_of_anodyneExtensions h⟩, ?_⟩
  rintro ⟨hm, hi⟩
  exact anodyneExtensions_of_mono_of_isIso_toKanHomotopyCategory_map f hi

/-- The actual Ex∞ unit is an anodyne extension into a Kan complex. -/
theorem anodyneExtensions_exInfinityUnit (X : SSet.{u}) :
    SSet.anodyneExtensions (exInfinityUnit.app X) :=
  (anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map _).2
    ⟨mono_exInfinityUnit_app X, isIso_toKanHomotopyCategory_map_exInfinityUnit X⟩

end

end LeanFormalizations.Quasicategories
