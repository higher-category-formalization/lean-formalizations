module

public import LeanFormalizations.Quasicategories.ExInfinity
public import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.ExUnitHomotopy
import LeanFormalizations.Quasicategories.KanSequentialGluing
import LeanFormalizations.Quasicategories.SubdivisionAnodyne
import LeanFormalizations.Quasicategories.SubdivisionLastVertexEquivalence

/-!
# Weak equivalence of the actual Ex∞ unit

Testing against Kan complexes first gives the equivalence for the last-vertex
mate `X ⟶ Ex X`. The sequential colimit comparison then inverts the actual
unit `X ⟶ Ex∞ X`, as in [Kerodon, Proposition 3.3.6.7](https://kerodon.net/tag/00ZH).
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem kanComplex_ex_of_kan (Y : SSet.{u}) [Y.KanComplex] : (SSet.ex.obj Y).KanComplex := by
  let : Fibration (SSet.ex.map (terminal.from Y)) := fibration_ex_map (terminal.from Y)
  let p := terminal.from (SSet.ex.obj (⊤_ SSet.{u}))
  have : IsIso p := isIso_of_isTerminal
    (terminalIsTerminal.isTerminalObj SSet.ex) terminalIsTerminal _
  apply (isFibrant_iff _).2
  rw [show terminal.from (SSet.ex.obj Y) = SSet.ex.map (terminal.from Y) ≫ p from
    terminalIsTerminal.hom_ext _ _]
  infer_instance

private theorem bijective_pre_sdLastVertex (A Y : SSet.{u}) [Y.KanComplex] :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((pre (sdLastVertex.app A)).app Y)) :=
  (isIso_toKanHomotopyCategory_map_iff_kanTests _).mp
    (isIso_toKanHomotopyCategory_map_sdLastVertex A) Y

private theorem exUnit_left_homotopy_inverse (Y : SSet.{u}) [Y.KanComplex] :
    ∃ r : SSet.ex.obj Y ⟶ Y, Nonempty (SSet.Homotopy (exUnit.app Y ≫ r) (𝟙 Y)) := by
  let : ((𝟭 SSet).obj Y).KanComplex := inferInstanceAs Y.KanComplex
  let ε : SSet.sd.obj (SSet.ex.obj Y) ⟶ Y := SSet.sdExAdjunction.counit.app Y
  obtain ⟨z, hz⟩ :=
    (bijective_pre_sdLastVertex (SSet.ex.obj Y) Y).surjective (functionSpaceIsoClass ε)
  obtain ⟨r, rfl⟩ := functionSpaceIsoClass_surjective (SSet.ex.obj Y) Y z
  rw [pre_functionSpaceIsoClass] at hz
  have hn := sdLastVertex.naturality (exUnit.app Y)
  change SSet.sd.map (exUnit.app Y) ≫ sdLastVertex.app (SSet.ex.obj Y) =
    sdLastVertex.app Y ≫ exUnit.app Y at hn
  refine ⟨r, (functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mp ?_⟩
  apply (bijective_pre_sdLastVertex Y Y).injective
  simp only [pre_functionSpaceIsoClass]
  change functionSpaceIsoClass (sdLastVertex.app Y ≫ exUnit.app Y ≫ r) =
    functionSpaceIsoClass (sdLastVertex.app Y)
  rw [← Category.assoc, ← hn, Category.assoc,
    ← pre_functionSpaceIsoClass (SSet.sd.map (exUnit.app Y)), hz, pre_functionSpaceIsoClass]
  exact congrArg functionSpaceIsoClass (exUnit_adjoint Y)

private theorem ex_preserves_homotopy {A B : SSet.{u}} {f g : A ⟶ B} (H : SSet.Homotopy f g) :
    Nonempty (SSet.Homotopy (SSet.ex.map f) (SSet.ex.map g)) := by
  let adj := SSet.sdExAdjunction.{u}
  let ε : SSet.sd.obj (SSet.ex.obj A) ⟶ A := adj.counit.app A
  have hε : adj.homEquiv (SSet.ex.obj A) A ε = 𝟙 _ := by
    apply (adj.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, adj.homEquiv_counit, SSet.sd.map_id, Category.id_comp]
  obtain ⟨K⟩ := KanHomotopyCategory.homotopy_precomp ε H
  have h := exHomotopyOfSubdivision K
  change SSet.Homotopy (adj.homEquiv _ _ (ε ≫ f)) (adj.homEquiv _ _ (ε ≫ g)) at h
  rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right, hε,
    Category.id_comp, Category.id_comp] at h
  exact ⟨h⟩

/-- The last-vertex mate into `Ex` is inverted by Kan replacement for every simplicial set. -/
theorem isIso_toKanHomotopyCategory_map_exUnit (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (exUnit.app X)) := by
  let R := SSet.ex.{u}
  let ρ : X ⟶ R.obj X := exUnit.app X
  apply (isIso_toKanHomotopyCategory_map_iff_kanTests ρ).mpr
  intro Y _
  let ρY : Y ⟶ R.obj Y := exUnit.app Y
  let : (R.obj Y).KanComplex := kanComplex_ex_of_kan Y
  let : ((𝟭 SSet).obj Y).KanComplex := inferInstanceAs Y.KanComplex
  obtain ⟨r, hleft⟩ := exUnit_left_homotopy_inverse Y
  have hr : functionSpaceIsoClass (ρY ≫ r) = functionSpaceIsoClass (𝟙 Y) :=
    (functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mpr hleft
  have hpost (f : R.obj X ⟶ Y) :
      functionSpaceIsoClass ((f ≫ ρY) ≫ r) = functionSpaceIsoClass f := by
    rw [Category.assoc, ← pre_functionSpaceIsoClass, hr, pre_functionSpaceIsoClass,
      Category.comp_id]
  obtain ⟨hX⟩ := exUnitHomotopy X
  have hcomp (f : R.obj X ⟶ Y) :
      functionSpaceIsoClass (R.map (ρ ≫ f)) = functionSpaceIsoClass (f ≫ ρY) := by
    have hn : f ≫ ρY = exUnit.app (R.obj X) ≫ R.map f := exUnit.naturality f
    rw [R.map_comp, hn]
    exact ((functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mpr
      (KanHomotopyCategory.homotopy_postcomp hX (R.map f))).symm
  constructor
  · intro a b h
    obtain ⟨f, rfl⟩ := functionSpaceIsoClass_surjective (R.obj X) Y a
    obtain ⟨g, rfl⟩ := functionSpaceIsoClass_surjective (R.obj X) Y b
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass] at h
    obtain ⟨H⟩ := (functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mp h
    have hh : functionSpaceIsoClass (R.map (ρ ≫ f)) = functionSpaceIsoClass (R.map (ρ ≫ g)) :=
      (functionSpaceIsoClass_eq_iff_homotopy_of_kan _ _).mpr (ex_preserves_homotopy H)
    have hc := (hcomp f).symm.trans (hh.trans (hcomp g))
    have Hpost := congrArg (fun a ↦ (hoFunctor ⋙ isomorphismClasses).map ((ihom (R.obj X)).map r) a) hc
    rwa [post_functionSpaceIsoClass, post_functionSpaceIsoClass, hpost, hpost] at Hpost
  · intro z
    obtain ⟨f, rfl⟩ := functionSpaceIsoClass_surjective X Y z
    have hn : f ≫ ρY = ρ ≫ R.map f := exUnit.naturality f
    refine ⟨functionSpaceIsoClass (R.map f ≫ r), ?_⟩
    rw [pre_functionSpaceIsoClass, ← Category.assoc, ← hn, Category.assoc,
      ← pre_functionSpaceIsoClass, hr, pre_functionSpaceIsoClass, Category.comp_id]

/-- The actual unit into the sequential extension is inverted by Kan replacement. -/
theorem isIso_toKanHomotopyCategory_map_exInfinityUnit (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (exInfinityUnit.app X)) := by
  let F : ℕ ⥤ SSet.{u} := exSequence ⋙ (evaluation _ _).obj X
  let α : (CategoryTheory.Functor.const ℕ).obj X ⟶ F :=
    { app := fun n ↦ F.map (homOfLE (Nat.zero_le n))
      naturality := fun i j f ↦ by
        change 𝟙 (F.obj 0) ≫ F.map (homOfLE (Nat.zero_le j)) = F.map (homOfLE (Nat.zero_le i)) ≫ F.map f
        rw [Category.id_comp, ← F.map_comp]
        exact congrArg F.map (Subsingleton.elim _ _) }
  apply isIso_toKanHomotopyCategory_map_of_isColimit_sequence
    (isColimitConstCocone ℕ X) (exInfinityIsColimit X) α (exInfinityUnit.app X)
  · intro n
    change 𝟙 (F.obj 0) ≫ (exInfinityCocone X).ι.app 0 =
      F.map (homOfLE (Nat.zero_le n)) ≫ (exInfinityCocone X).ι.app n
    rw [Category.id_comp]
    exact ((exInfinityCocone X).w (homOfLE (Nat.zero_le n))).symm
  · intro n
    change IsIso (toKanHomotopyCategory.map (F.map (homOfLE (Nat.zero_le n))))
    induction n with
    | zero =>
      rw [show homOfLE (Nat.zero_le 0) = 𝟙 0 from Subsingleton.elim _ _, F.map_id,
        toKanHomotopyCategory.map_id]
      infer_instance
    | succ n ih =>
      have w : homOfLE (Nat.zero_le (n + 1)) =
        homOfLE (Nat.zero_le n) ≫ homOfLE (Nat.le_succ n) := Subsingleton.elim _ _
      have ws : F.map (homOfLE (Nat.le_succ n)) = exUnit.app ((exIterate n).obj X) :=
        exSequence_map_succ_app n X
      have hStep : IsIso (toKanHomotopyCategory.map (F.map (homOfLE (Nat.le_succ n)))) := by
        rw [ws]
        exact isIso_toKanHomotopyCategory_map_exUnit ((exIterate n).obj X)
      rw [w, F.map_comp, toKanHomotopyCategory.map_comp]
      infer_instance

end

end LeanFormalizations.Quasicategories
