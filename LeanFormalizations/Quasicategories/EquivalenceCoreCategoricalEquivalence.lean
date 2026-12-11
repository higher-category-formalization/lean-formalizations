module

public import LeanFormalizations.Quasicategories.CategoricalInverses
public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration

import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# Categorical equivalences on equivalence cores

Coherent homotopies of maps of quasicategories restrict through their equivalence cores.
A categorical equivalence therefore gives a simplicial homotopy equivalence of the
actual cores. For an isofibration, the induced Kan fibration lifts every
monomorphism. See Riehl–Verity, Corollary 1.1.16 and Definition 1.1.23.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst hom_ext lift lift_fst_assoc lift_snd tensorProductIsBinaryProduct)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Isomorphic function-space vertices give a homotopy on the coherent cylinder. -/
theorem exists_coherentCylinder_of_functionSpaceIsoClass_eq {A B : SSet.{u}} [B.Quasicategory]
    {f g : A ⟶ B} (h : functionSpaceIsoClass f = functionSpaceIsoClass g) :
    ∃ H : A ⊗ coherentIso.{u} ⟶ B,
      lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = f ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = g := by
  obtain ⟨e⟩ : Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv A B f) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv A B g)) := Quotient.exact h
  obtain ⟨k, hf, hg⟩ := exists_coherentIso_of_isomorphic_vertices e
  have endpoint (i : coherentIso.{u} _⦋0⦌) (a : A ⟶ B)
      (hi : k.app (op ⦋0⦌) i = functionSpaceVertexEquiv A B a) :
      lift (𝟙 A) (SSet.const i) ≫ uncurry k = a := by
    let zero := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
    let atZero : A ⟶ A ⊗ (Δ[0] : SSet.{u}) := lift (𝟙 A) (SSet.const zero)
    let vi : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const i
    have hvi : vi ≫ k = functionSpaceDiagramPoint a := by
      rw [show vi = SSet.yonedaEquiv.symm i from (SSet.yonedaEquiv_symm_zero i).symm,
        SSet.yonedaEquiv_symm_comp, hi]
    have hs : atZero ≫ (A ◁ vi) = lift (𝟙 A) (SSet.const i) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [atZero]
      · simp [atZero, vi, SSet.comp_const]
    have hpoint := uncurry_functionSpaceDiagramPoint a (Δ[0] : SSet.{u})
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ from
      stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hpoint
    rw [← hs, Category.assoc, ← uncurry_natural_left, hvi, hpoint, lift_fst_assoc, Category.id_comp]
  exact ⟨uncurry k, endpoint _ _ hf, endpoint _ _ hg⟩

private theorem kanComplex_tensor_coherentIso (K : SSet.{u}) [K.KanComplex] :
    (K ⊗ coherentIso.{u}).KanComplex := by
  let J := SSet.modelCategoryQuillen.J.{u}
  have h : J.rlp (terminal.from coherentIso.{u}) :=
    antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from
  have hfst : J.rlp (fst K coherentIso.{u}) :=
    J.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (tensorProductIsBinaryProduct K coherentIso.{u}) terminalIsTerminal).flip h
  refine (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2 ?_)
  rw [terminalIsTerminal.hom_ext (terminal.from _) (fst K coherentIso.{u} ≫ terminal.from K)]
  exact J.rlp.comp_mem _ _ hfst ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)

/-- A coherent homotopy of ambient maps yields an ordinary simplicial homotopy of their core maps. -/
theorem homotopy_equivalenceCoreMap_of_coherentCylinder {X Y : SSet.{u}} [X.Quasicategory]
    {f g : X ⟶ Y} (H : X ⊗ coherentIso.{u} ⟶ Y)
    (h₀ : lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ H = f)
    (h₁ : lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ H = g) :
    Nonempty (SSet.Homotopy (equivalenceCoreMap f) (equivalenceCoreMap g)) := by
  let K := (equivalenceCore X : SSet.{u})
  let inc : K ⟶ X := (equivalenceCore X).ι
  let : K.KanComplex := kanComplex_equivalenceCore X
  let : (K ⊗ coherentIso.{u}).KanComplex := kanComplex_tensor_coherentIso K
  let e := equivalenceCoreLiftEquiv (K ⊗ coherentIso.{u}) Y
  let coreH := e.symm ((inc ▷ coherentIso.{u}) ≫ H)
  have hcore : coreH ≫ (equivalenceCore Y).ι = (inc ▷ coherentIso.{u}) ≫ H :=
    e.apply_symm_apply _
  have endpoint (v : coherentIso.{u} _⦋0⦌) (a : X ⟶ Y)
      (ha : lift (𝟙 X) (SSet.const v) ≫ H = a) :
      lift (𝟙 K) (SSet.const v) ≫ coreH = equivalenceCoreMap a := by
    apply (cancel_mono (equivalenceCore Y).ι).1
    rw [Category.assoc, hcore, equivalenceCoreMap_ι]
    have hv : lift (𝟙 K) (SSet.const v) ≫ (inc ▷ coherentIso.{u}) =
        inc ≫ lift (𝟙 X) (SSet.const v) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hv, Category.assoc, ha]
  exact ⟨homotopyOfCoherentCylinder coreH (endpoint _ _ h₀) (endpoint _ _ h₁)⟩

/-- A categorical equivalence induces an actual simplicial homotopy equivalence of the cores. -/
theorem hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : categoricalEquivalences f) : HasSimplicialHomotopyInverse (equivalenceCoreMap f) := by
  obtain ⟨g, hX, hY⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  obtain ⟨HX, HX₀, HX₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq hX
  obtain ⟨HY, HY₀, HY₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq hY
  refine ⟨equivalenceCoreMap g, ?_, ?_⟩
  · change Nonempty (SSet.Homotopy (equivalenceCoreFunctor.map f ≫ equivalenceCoreFunctor.map g)
      (𝟙 (equivalenceCoreFunctor.obj X)))
    rw [← equivalenceCoreFunctor.map_comp, ← equivalenceCoreFunctor.map_id X]
    exact homotopy_equivalenceCoreMap_of_coherentCylinder HX HX₀ HX₁
  · change Nonempty (SSet.Homotopy (equivalenceCoreFunctor.map g ≫ equivalenceCoreFunctor.map f)
      (𝟙 (equivalenceCoreFunctor.obj Y)))
    rw [← equivalenceCoreFunctor.map_comp, ← equivalenceCoreFunctor.map_id Y]
    exact homotopy_equivalenceCoreMap_of_coherentCylinder HY HY₀ HY₁

/-- The core of an isofibration that is a categorical equivalence lifts every monomorphism. -/
theorem rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
    {X Y : SSet.{u}} [Y.Quasicategory] {f : X ⟶ Y}
    (hp : quasicategoryIsofibrations f) (hf : categoricalEquivalences f) :
    (monomorphisms SSet.{u}).rlp (equivalenceCoreMap f) := by
  let : InnerFibration f := ((quasicategoryIsofibrations_iff f).1 hp).1
  let : X.Quasicategory := quasicategory_of_innerFibration f
  let : (equivalenceCore X : SSet.{u}).KanComplex := kanComplex_equivalenceCore X
  let : (equivalenceCore Y : SSet.{u}).KanComplex := kanComplex_equivalenceCore Y
  let : Fibration (equivalenceCoreMap f) := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations f hp
  obtain ⟨g, ⟨h₀⟩, ⟨h₁⟩⟩ :=
    hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hf
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse (equivalenceCoreMap f) g h₀ h₁

end LeanFormalizations.Quasicategories
