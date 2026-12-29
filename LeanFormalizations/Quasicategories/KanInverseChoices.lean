module

public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
public import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import all LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance

/-!
# The first contraction of half-adjoint data

For a fixed equivalence φ of Kan complexes the space of ψ together
with σ from ψφ to the identity is contractible. This is the external
first contraction in [A2 §4](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#4-forgetting-coherence).
The space retains the full homotopy. Every ψ occurring in a pair is
itself an equivalence.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
open MorphismProperty SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.KanInverseChoices

open SimplicialMappingPath

noncomputable section

/-- The outgoing path replacement of a Kan equivalence is trivial
over the target. The source retraction is evaluation on the input. -/
theorem trivial_target {X Y : SSet.{v}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (hf : HasSimplicialHomotopyInverse f) :
    (monomorphisms SSet.{v}).rlp (target f) := by
  let : Fibration (target f) :=
    fibration_pathProjection (IsPullback.of_hasPullback (arrowEndpoint Y 0) f)
  let : KanComplex (obj f) := isFibrant_of_fibration (target f)
  have hr : HasSimplicialHomotopyInverse (source f) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      ((monomorphisms SSet.{v}).rlp.pullback_snd _ _ (rlp_monomorphisms_sourceEndpoint Y))
  have h := (homotopyInverse_section_comp_iff (inclusion_source f) hr (target f)).mp
    (by rwa [inclusion_target])
  obtain ⟨g, ⟨a⟩, ⟨b⟩⟩ := h
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ g a b

variable {K L T : SSet.{v}} (φ : K ⟶ L)

/-- Precomposition sends ψ to ψφ. -/
abbrev restrict := (pre φ).app K

local notation "F" => restrict φ
local notation "I" => functionSpaceDiagramPoint (𝟙 K)

/-- The homotopy fiber over the identity, with paths ending there. -/
abbrev choices := pullback (target F) I
abbrev projection := pullback.snd (target F) I
abbrev inverse := pullback.fst (target F) I ≫ source F
abbrev witness := pullback.fst (target F) I ≫ path F

local notation "P" => choices φ
local notation "p" => projection φ
local notation "m" => inverse φ
local notation "s" => witness φ
local notation "M" => Functor.obj (ihom K) K

theorem endpoints :
    s ≫ arrowEndpoint M 0 = m ≫ F ∧ s ≫ arrowEndpoint M 1 = p ≫ I := by
  constructor
  · rw [witness, inverse, Category.assoc, path_initial, Category.assoc]
  · rw [witness, Category.assoc]
    exact pullback.condition

section Contraction

variable [K.KanComplex] [L.KanComplex]

theorem restrict_inverse (hφ : HasSimplicialHomotopyInverse φ) :
    HasSimplicialHomotopyInverse F := by
  have h := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr hφ
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan F).mp
    ((categoricalEquivalences_iff_pre φ).mp h K)

theorem trivial_projection (hφ : HasSimplicialHomotopyInverse φ) :
    (monomorphisms SSet.{v}).rlp p :=
  (monomorphisms SSet.{v}).rlp.pullback_snd _ _ (trivial_target F (restrict_inverse φ hφ))

theorem contractible (hφ : HasSimplicialHomotopyInverse φ) :
    HasSimplicialHomotopyInverse p :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_projection φ hφ)

end Contraction

/-- ψ may vary over the whole parameter. The endpoints of σ are
the actual composite and the constant identity. -/
abbrev Data (T : SSet.{v}) :=
  {d : (L ⊗ T ⟶ K) × (Δ[1] ⊗ T ⟶ M) //
    leftCylinderEndpoint 0 T ≫ d.2 = curry (φ ▷ T ≫ d.1) ∧
    leftCylinderEndpoint 1 T ≫ d.2 = stdSimplex.isTerminalObj₀.from T ≫ I}

def assemble (z : Data φ T) : T ⟶ P :=
  pullback.lift (pullback.lift (curry z.val.2) (curry z.val.1) (by
    rw [curry_arrowEndpoint, z.property.1, restrict, curry_pre_app]))
    (stdSimplex.isTerminalObj₀.from T) (by
      rw [target, path, pullback.lift_fst_assoc, curry_arrowEndpoint, z.property.2])

theorem assemble_spec (z : Data φ T) :
    assemble φ z ≫ m = curry z.val.1 ∧ assemble φ z ≫ s = curry z.val.2 := by
  simp only [assemble, inverse, SimplicialMappingPath.source, witness, path,
    pullback.lift_snd, pullback.lift_fst, pullback.lift_fst_assoc, and_self]

theorem ext {x y : T ⟶ P} (hm : x ≫ m = y ≫ m) (hs : x ≫ s = y ≫ s) : x = y := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [Category.assoc, Category.assoc]
    exact hs
  · rw [Category.assoc, Category.assoc]
    exact hm

@[expose] def families (T : SSet.{v}) : (T ⟶ P) ≃ Data φ T where
  toFun z := ⟨(uncurry (z ≫ m), uncurry (z ≫ s)), by
    dsimp only
    obtain ⟨a, b⟩ := endpoints φ
    rw [← curry_arrowEndpoint, ← curry_arrowEndpoint, curry_uncurry, Category.assoc z s,
      Category.assoc z s, a, b, ← curry_pre_app, curry_uncurry, Category.assoc z m,
      ← Category.assoc z p, stdSimplex.isTerminalObj₀.hom_ext (z ≫ p)
        (stdSimplex.isTerminalObj₀.from T)]
    exact ⟨rfl, rfl⟩⟩
  invFun := assemble φ
  left_inv z := by
    apply ext φ
    · exact (assemble_spec _ _).1.trans (curry_uncurry _)
    · exact (assemble_spec _ _).2.trans (curry_uncurry _)
  right_inv z := by
    apply Subtype.ext
    obtain ⟨a, b⟩ := assemble_spec φ z
    simp only [a, b, uncurry_curry]

theorem families_val (z : T ⟶ P) :
    (families φ T z).val = (uncurry (z ≫ m), uncurry (z ≫ s)) := rfl

theorem families_pre {U : SSet.{v}} (z : T ⟶ P) (i : U ⟶ T) :
    (families φ U (i ≫ z)).val =
      (L ◁ i ≫ (families φ T z).val.1, Δ[1] ◁ i ≫ (families φ T z).val.2) := by
  rw [families_val, families_val]
  simp only [Category.assoc, uncurry_natural_left i]

private theorem point_exists {X Y : SSet.{v}} (z : Δ[0] ⟶ (ihom X).obj Y) :
    ∃ f, z = functionSpaceDiagramPoint f :=
  ⟨(functionSpaceVertexEquiv _ _).symm (SSet.yonedaEquiv z), by
    rw [functionSpaceDiagramPoint, Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩

private theorem point_injective {X Y : SSet.{v}} :
    Function.Injective (functionSpaceDiagramPoint (B := X) (Y := Y)) :=
  fun _ _ e ↦ (functionSpaceVertexEquiv _ _).injective (SSet.yonedaEquiv.symm.injective e)

/-- A prescribed pair gives a point, with the very same cylinder. -/
theorem from_homotopy (ψ : L ⟶ K) (σ : SSet.Homotopy (φ ≫ ψ) (𝟙 K)) :
    ∃ z : Δ[0] ⟶ P, z ≫ m = functionSpaceDiagramPoint ψ ∧
      z ≫ s = functionSpaceDiagramPoint (curry σ.h) := by
  let d := fst _ Δ[0] ≫ curry σ.h
  have hd : leftCylinderEndpoint 0 Δ[0] ≫ d = curry (φ ▷ Δ[0] ≫ fst _ Δ[0] ≫ ψ) := by
    rw [show d = fst _ Δ[0] ≫ curry σ.h from rfl,
      leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc, ← stdSimplex.δ_one_eq_const,
      ← curry_natural_left, whiskerLeft_δ_source, Category.assoc, σ.h₀,
      CartesianMonoidalCategory.whiskerRight_fst_assoc]
  have he : leftCylinderEndpoint 1 Δ[0] ≫ d = stdSimplex.isTerminalObj₀.from Δ[0] ≫ I := by
    rw [show d = fst _ Δ[0] ≫ curry σ.h from rfl,
      leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc, ← stdSimplex.δ_zero_eq_const,
      ← curry_natural_left, whiskerLeft_δ_target, Category.assoc, σ.h₁, curry_fst,
      stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]
  let z : Data φ Δ[0] := ⟨(fst _ _ ≫ ψ, d), hd, he⟩
  obtain ⟨a, b⟩ := assemble_spec φ z
  exact ⟨_, a.trans (curry_fst ψ), b.trans (curry_fst _)⟩

/-- Every point gives an actual inverse candidate and a simplicial
homotopy in the order ψφ to identity. -/
theorem to_homotopy (z : Δ[0] ⟶ P) :
    ∃ (ψ : L ⟶ K) (σ : SSet.Homotopy (φ ≫ ψ) (𝟙 K)),
      z ≫ m = functionSpaceDiagramPoint ψ ∧ z ≫ s = functionSpaceDiagramPoint (curry σ.h) := by
  obtain ⟨ψ, hψ⟩ := point_exists (z ≫ m)
  obtain ⟨t, ht⟩ := point_exists (z ≫ s)
  have h := (families φ Δ[0] z).property
  rw [families_val] at h
  dsimp only at h
  rw [ht, hψ, uncurry_point, uncurry_point, leftCylinderEndpoint, leftCylinderEndpoint,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst_assoc,
    ← stdSimplex.δ_one_eq_const, ← stdSimplex.δ_zero_eq_const,
    CartesianMonoidalCategory.whiskerRight_fst_assoc, curry_fst,
    stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp] at h
  have h₀ := h.1
  have h₁ := h.2
  rw [← curry_uncurry t, ← curry_natural_left, whiskerLeft_δ_source,
    Category.assoc, curry_fst] at h₀
  rw [← curry_uncurry t, ← curry_natural_left, whiskerLeft_δ_target,
    Category.assoc, curry_fst] at h₁
  let σ := simplicialHomotopyOfCylinder (uncurry t) (point_injective h₀) (point_injective h₁)
  refine ⟨ψ, σ, hψ, ?_⟩
  change z ≫ s = functionSpaceDiagramPoint (curry (uncurry t))
  rwa [curry_uncurry]

/-- Keeping the full first homotopy already forces the inverse map
to be an equivalence whenever φ is one. -/
theorem inverse_equivalence [K.KanComplex] [L.KanComplex]
    (hφ : HasSimplicialHomotopyInverse φ) (z : Δ[0] ⟶ P)
    (ψ : L ⟶ K) (e : z ≫ m = functionSpaceDiagramPoint ψ) :
    HasSimplicialHomotopyInverse ψ := by
  obtain ⟨ψ', σ, eq, _⟩ := to_homotopy φ z
  have h : ψ' = ψ := point_injective (eq.symm.trans e)
  subst ψ'
  apply InverseLimitMatching.homotopyInverse_of_comp_left φ ψ hφ
  refine ⟨𝟙 _, ?_, ?_⟩
  · rw [Category.comp_id]
    exact ⟨σ⟩
  · rw [Category.id_comp]
    exact ⟨σ⟩

end

end LeanFormalizations.Quasicategories.KanInverseChoices
