module

public import LeanFormalizations.Quasicategories.BasedKanMappingLoops
public import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# The second contraction of half-adjoint data

In the external Kan case of
[A2 §4](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#4-forgetting-coherence)
keep φ and ψ fixed. Over the whole space of σ, the projection
forgetting (ρ,h) lifts every monomorphism. Here h starts at σψ
and ends at the postcomposition of ρ by ψ.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
open MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.HalfAdjointCompletion

noncomputable section

section Paths

variable {X Y : SSet.{v}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y)

private theorem target_fibration (Y : SSet.{v}) [Y.KanComplex] :
    Fibration (arrowEndpoint Y 1) := by
  let : Fibration (snd Y Y) := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct Y Y) terminalIsTerminal)
      ((modelCategoryQuillen.fibration_iff _).1 (inferInstance : Fibration (terminal.from Y))))
  let := fibration_arrowEndpoints Y
  rw [show arrowEndpoint Y 1 = arrowEndpoints Y ≫ snd Y Y by simp [arrowEndpoints]]
  infer_instance

/-- A point of X and a path ending at its image. -/
abbrev incoming := pullback f (arrowEndpoint Y 1)
abbrev value := pullback.fst f (arrowEndpoint Y 1)
abbrev path := pullback.snd f (arrowEndpoint Y 1)
abbrev start := path f ≫ arrowEndpoint Y 0

/-- Endpoint 0 remains free. First extend the X-component, then lift
the entire family of paths with both endpoints prescribed. -/
theorem start_fibration : Fibration (start f) := by
  apply (modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  let : HasLiftingProperty i (terminal.from X) :=
    (modelCategoryQuillen.fibration_iff _).1 inferInstance i hi
  let : HasLiftingProperty i (arrowEndpoints Y) :=
    (modelCategoryQuillen.fibration_iff _).1 (fibration_arrowEndpoints Y) i hi
  constructor
  intro a b sq
  have v : CommSq (a ≫ value f) i (terminal.from X) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  have h : CommSq (a ≫ path f) i (arrowEndpoints Y) (lift b (v.lift ≫ f)) := by
    constructor
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst] using sq.w
    · simp only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd,
        ← Category.assoc i v.lift, v.fac_left, value, path, pullback.condition]
  have e : h.lift ≫ arrowEndpoint Y 1 = v.lift ≫ f := by
    simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd]
      using congrArg (· ≫ snd Y Y) h.fac_right
  refine CommSq.HasLift.mk' ⟨pullback.lift v.lift h.lift e.symm, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, v.fac_left]
    · rw [Category.assoc, pullback.lift_snd, h.fac_left]
  · change pullback.lift _ _ _ ≫ pullback.snd f (arrowEndpoint Y 1) ≫ arrowEndpoint Y 0 = _
    rw [pullback.lift_snd_assoc]
    simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst]
      using congrArg (· ≫ fst Y Y) h.fac_right

theorem start_trivial (hf : HasSimplicialHomotopyInverse f) :
    (monomorphisms SSet.{v}).rlp (start f) := by
  let := target_fibration Y
  let := start_fibration f
  let : KanComplex (incoming f) := isFibrant_of_fibration (start f)
  let : KanComplex ((ihom Δ[1]).obj Y) := isFibrant_of_fibration (arrowEndpoint Y 1)
  have h : HasSimplicialHomotopyInverse (path f) :=
    hasSimplicialHomotopyInverse_pullback_snd_of_fibration _ _ hf
  have k := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_sourceEndpoint Y)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 k
  have s : IsIso (toKanHomotopyCategory.map (start f)) := by
    rw [start, Functor.map_comp]
    infer_instance
  obtain ⟨g, ⟨a⟩, ⟨b⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 s
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ g a b

end Paths

section Change

variable {X Y T : SSet.{v}} (f : X ⟶ Y) (x y : X _⦋0⦌)
  {x' y' : Y _⦋0⦌} (e : f.app _ x = x') (d : f.app _ y = y')

private def along : cylinderMappingFiber x y ⟶ cylinderMappingFiber x' y' := by
  subst x' y'
  exact cylinderMappingFiberMap f x y

abbrev run {x y : X _⦋0⦌} (z : T ⟶ cylinderMappingFiber x y) :=
  (cylinderMappingFiberHomEquiv x y z).val

private theorem along_value (z : T ⟶ cylinderMappingFiber x y) :
    run (z ≫ along f x y e d) = run z ≫ f := by
  subst x' y'
  exact cylinderMappingFiberMap_homEquiv f x y z

private theorem along_inverse [X.KanComplex] [Y.KanComplex]
    (hf : categoricalEquivalences f) :
    HasSimplicialHomotopyInverse (along f x y e d) := by
  subst x' y'
  exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap f hf x y

end Change

variable {K L T : SSet.{v}} (φ : K ⟶ L) (ψ : L ⟶ K)

abbrev homotopies {X Y : SSet.{v}} (f g : X ⟶ Y) :=
  cylinderMappingFiber (functionSpaceVertexEquiv _ _ f) (functionSpaceVertexEquiv _ _ g)

abbrev sigmas := homotopies (φ ≫ ψ) (𝟙 K)
abbrev rhos := homotopies (ψ ≫ φ) (𝟙 L)
abbrev whiskered := homotopies (ψ ≫ φ ≫ ψ) ψ

/-- Substitute ψ in σ. -/
def substitute : sigmas φ ψ ⟶ whiskered φ ψ :=
  along ((pre ψ).app K) _ _ (functionSpaceVertexEquiv_pre ψ (φ ≫ ψ))
    ((functionSpaceVertexEquiv_pre ψ (𝟙 K)).trans (congrArg _ (Category.comp_id ψ)))

/-- Postcompose ρ with ψ. -/
def postcompose : rhos φ ψ ⟶ whiskered φ ψ :=
  along ((ihom L).map ψ) _ _
    ((functionSpaceVertexEquiv_post (ψ ≫ φ) ψ).trans (congrArg _ (Category.assoc ψ φ ψ)))
    ((functionSpaceVertexEquiv_post (𝟙 L) ψ).trans (congrArg _ (Category.id_comp ψ)))

theorem substitute_value (σ : T ⟶ sigmas φ ψ) :
    run (σ ≫ substitute φ ψ) = run σ ≫ (pre ψ).app K := by
  unfold substitute
  apply along_value

theorem postcompose_value (ρ : T ⟶ rhos φ ψ) :
    run (ρ ≫ postcompose φ ψ) = run ρ ≫ (ihom L).map ψ := by
  unfold postcompose
  apply along_value

theorem postcompose_inverse [K.KanComplex] [L.KanComplex]
    (hψ : HasSimplicialHomotopyInverse ψ) :
    HasSimplicialHomotopyInverse (postcompose φ ψ) := by
  have h := (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan ψ).mpr hψ
  unfold postcompose
  apply along_inverse
  exact h.ihom_map L

local notation "S" => sigmas φ ψ
local notation "R" => rhos φ ψ
local notation "M" => whiskered φ ψ
local notation "u" => substitute φ ψ
local notation "w" => postcompose φ ψ

/-- The homotopies σ, ρ and the path between their two whiskerings. -/
abbrev triples := pullback (start w) u
abbrev sigma := pullback.snd (start w) u
abbrev rho := pullback.fst (start w) u ≫ value w
abbrev coherence := pullback.fst (start w) u ≫ path w

local notation "P" => triples φ ψ
local notation "s" => sigma φ ψ
local notation "r" => rho φ ψ
local notation "c" => coherence φ ψ

theorem endpoints : c ≫ arrowEndpoint M 0 = s ≫ u ∧
    c ≫ arrowEndpoint M 1 = r ≫ w := by
  constructor
  · rw [coherence, Category.assoc]
    exact pullback.condition
  · rw [coherence, rho, Category.assoc, Category.assoc]
    exact congrArg (pullback.fst (start w) u ≫ ·) (pullback.condition (f := w)).symm

/-- Parameterized data. The path goes from substitution to postcomposition. -/
abbrev Data (T : SSet.{v}) :=
  {z : (T ⟶ S) × (T ⟶ R) × (Δ[1] ⊗ T ⟶ M) //
    leftCylinderEndpoint 0 T ≫ z.2.2 = z.1 ≫ u ∧
    leftCylinderEndpoint 1 T ≫ z.2.2 = z.2.1 ≫ w}

def assemble (z : Data φ ψ T) : T ⟶ P :=
  pullback.lift (pullback.lift z.val.2.1 (curry z.val.2.2) (by
    rw [curry_arrowEndpoint, z.property.2])) z.val.1 (by
      rw [start, path, pullback.lift_snd_assoc, curry_arrowEndpoint, z.property.1])

private theorem assemble_spec (z : Data φ ψ T) :
    assemble φ ψ z ≫ s = z.val.1 ∧ assemble φ ψ z ≫ r = z.val.2.1 ∧
      assemble φ ψ z ≫ c = curry z.val.2.2 := by
  simp only [assemble, sigma, rho, value, coherence, path, pullback.lift_snd,
    pullback.lift_fst, pullback.lift_fst_assoc, and_self]

theorem ext {x y : T ⟶ P} (hs : x ≫ s = y ≫ s)
    (hr : x ≫ r = y ≫ r) (hc : x ≫ c = y ≫ c) : x = y := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) hs
  · rw [Category.assoc, Category.assoc]
    exact hr
  · rw [Category.assoc, Category.assoc]
    exact hc

@[expose] def families (T : SSet.{v}) : (T ⟶ P) ≃ Data φ ψ T where
  toFun x := ⟨(x ≫ s, x ≫ r, uncurry (x ≫ c)), by
    dsimp only
    obtain ⟨a, b⟩ := endpoints φ ψ
    rw [← curry_arrowEndpoint, ← curry_arrowEndpoint, curry_uncurry]
    simp only [Category.assoc, a, b, and_self]⟩
  invFun := assemble φ ψ
  left_inv x := by
    have h := assemble_spec (T := T) φ ψ
    apply ext φ ψ
    · exact (h _).1
    · exact (h _).2.1
    · exact (h _).2.2.trans (curry_uncurry _)
  right_inv z := by
    apply Subtype.ext
    obtain ⟨a, b, d⟩ := assemble_spec φ ψ z
    simp only [a, b, d, uncurry_curry]

theorem families_val (z : T ⟶ P) :
    (families φ ψ T z).val = (z ≫ s, z ≫ r, uncurry (z ≫ c)) := rfl

theorem families_pre {U : SSet.{v}} (z : T ⟶ P) (i : U ⟶ T) :
    (families φ ψ U (i ≫ z)).val =
      (i ≫ (families φ ψ T z).val.1, i ≫ (families φ ψ T z).val.2.1,
       Δ[1] ◁ i ≫ (families φ ψ T z).val.2.2) := by
  rw [families_val, families_val]
  simp only [Category.assoc, uncurry_natural_left i]

variable [K.KanComplex] [L.KanComplex]

/-- Relative form of the second contraction in A2 §4. -/
theorem trivial_sigma (hψ : HasSimplicialHomotopyInverse ψ) :
    (monomorphisms SSet.{v}).rlp s := by
  let : KanComplex R := cylinderMappingFiber_kanComplex _ _
  let : KanComplex M := cylinderMappingFiber_kanComplex _ _
  exact (monomorphisms SSet.{v}).rlp.pullback_snd _ _
    (start_trivial _ (postcompose_inverse φ ψ hψ))

theorem completion (hψ : HasSimplicialHomotopyInverse ψ) (σ : T ⟶ S) :
    (monomorphisms SSet.{v}).rlp (pullback.snd s σ) :=
  (monomorphisms SSet.{v}).rlp.pullback_snd _ _ (trivial_sigma φ ψ hψ)

/-- In particular the full space of coherent completions of a
specified first homotopy is contractible. -/
theorem contractible (hψ : HasSimplicialHomotopyInverse ψ) (σ : S _⦋0⦌) :
    HasSimplicialHomotopyInverse (pullback.snd s (SSet.const (X := Δ[0]) σ)) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (completion φ ψ hψ _)

/-- The point of the homotopy space represented by the supplied cylinder. -/
def ofHomotopy {X Y : SSet.{v}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    Δ[0] ⟶ homotopies f g := by
  refine (cylinderMappingFiberHomEquiv _ _).symm ⟨fst _ Δ[0] ≫ curry H.h, ?_, ?_⟩
  · rw [leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc,
      ← stdSimplex.δ_one_eq_const, ← curry_natural_left, whiskerLeft_δ_source, Category.assoc,
      H.h₀, curry_fst, functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero]
  · rw [leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc,
      ← stdSimplex.δ_zero_eq_const, ← curry_natural_left, whiskerLeft_δ_target, Category.assoc,
      H.h₁, curry_fst, functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero]

theorem ofHomotopy_value {X Y : SSet.{v}} {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    run (ofHomotopy H) = fst _ Δ[0] ≫ curry H.h := by
  rw [run, ofHomotopy, Equiv.apply_symm_apply]

theorem prescribed (hψ : HasSimplicialHomotopyInverse ψ)
    (σ : SSet.Homotopy (φ ≫ ψ) (𝟙 K)) :
    HasSimplicialHomotopyInverse (pullback.snd s (ofHomotopy σ)) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (completion φ ψ hψ _)

end

end LeanFormalizations.Quasicategories.HalfAdjointCompletion
