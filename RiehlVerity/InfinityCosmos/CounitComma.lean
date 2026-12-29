module

public import LeanFormalizations.InfinityCosmos.EligibleAdjunctionComparison
import all LeanFormalizations.InfinityCosmos.EligibleAdjunctionComparison
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
public import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths

/-!
# The variable counit comma projection

[Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Observations 4.4.9 and 4.4.14, pp.852–855](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=51).

Work on the comma side for each ordered pair of objects. Use the order
`(u,f)` for inputs to Lean's enriched composition and the order
`(source,target)` for endpoints. The data are candidates for counits,
without a triangle condition. We do not assume a global icon comparison.

Mathlib [pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L85-L117)
by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl
and Calle Sönne (copyright 2018 Kim Morrison),
[pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L105-L154)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison),
[simplicial categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L47-L66)
by Joël Riou (copyright 2024). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SimplicialCategory SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe u v w

namespace LeanFormalizations.InfinityCosmos.CounitComma

open Quasicategories HomotopyTwoCategory AdjunctionTriangles.Transpose

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

local notation "V" => SimplicialCategory.homEquiv'

variable (B A : C)

abbrev endpoints : sHom A B ⊗ sHom B A ⟶ sHom A A ⊗ sHom A A :=
  lift (sHomComp A B A) (SSet.const (V A A (𝟙 A)))

/-- The comma quasicategory of composition over the identity. -/
abbrev obj := Limits.pullback (arrowEndpoints (sHom A A)) (endpoints B A)

abbrev arrow : obj B A ⟶ (ihom Δ[1]).obj (sHom A A) := pullback.fst _ _
abbrev pair : obj B A ⟶ sHom A B ⊗ sHom B A := pullback.snd _ _
abbrev left : obj B A ⟶ sHom B A := pair B A ≫ snd _ _
abbrev right : obj B A ⟶ sHom A B := pair B A ≫ fst _ _

theorem iso_pair [Quasicategory (sHom A A)] :
    quasicategoryIsofibrations (pair B A) :=
  quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (quasicategoryIsofibrations_arrowEndpoints _)

theorem iso_left [Quasicategory (sHom A A)] [Quasicategory (sHom A B)] :
    quasicategoryIsofibrations (left B A) := by
  refine quasicategoryIsofibrations.comp_mem _ _ (iso_pair B A) ?_
  exact quasicategoryIsofibrations.of_isPullback
    (IsPullback.of_isLimit_binaryFan_of_isTerminal
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct _ _) terminalIsTerminal)
    (quasicategoryIsofibrations_terminal_from _)

theorem quasi [Quasicategory (sHom A A)] [Quasicategory (sHom A B)]
    [Quasicategory (sHom B A)] : Quasicategory (obj B A) := by
  have := ((quasicategoryIsofibrations_iff _).mp (iso_left B A)).1
  exact quasicategory_of_innerFibration (left B A)

variable {B A} {T : SSet.{v}}

/-- Classification at every parameter, retaining the whole counit cylinder. -/
theorem classify (f : T ⟶ sHom B A) (r : T ⟶ sHom A B)
    (ε : (Δ[1] : SSet.{v}) ⊗ T ⟶ sHom A A) :
    (leftCylinderEndpoint 0 T ≫ ε = lift r f ≫ sHomComp A B A ∧
      leftCylinderEndpoint 1 T ≫ ε = SSet.const (V A A (𝟙 A))) ↔
    ∃! h : T ⟶ obj B A, h ≫ left B A = f ∧ h ≫ right B A = r ∧
      h ≫ arrow B A = curry ε := by
  have eq : curry ε ≫ arrowEndpoints (sHom A A) = lift r f ≫ endpoints B A ↔
      leftCylinderEndpoint 0 T ≫ ε = lift r f ≫ sHomComp A B A ∧
        leftCylinderEndpoint 1 T ≫ ε = SSet.const (V A A (𝟙 A)) := by
    constructor
    · intro h
      have h₀ := congrArg (· ≫ fst _ _) h
      have h₁ := congrArg (· ≫ snd _ _) h
      simp only [arrowEndpoints, endpoints, Category.assoc, CartesianMonoidalCategory.lift_fst,
        CartesianMonoidalCategory.lift_snd, curry_arrowEndpoint, SSet.comp_const] at h₀ h₁
      exact ⟨h₀, h₁⟩
    · rintro ⟨h₀, h₁⟩
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [arrowEndpoints, endpoints, Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.lift_snd, curry_arrowEndpoint, SSet.comp_const, h₀, h₁]
  have hp (h : T ⟶ obj B A) (hl : h ≫ left B A = f) (hr : h ≫ right B A = r) :
      h ≫ pair B A = lift r f := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst]
      exact hr
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
      exact hl
  rw [← eq]
  constructor
  · intro w
    refine ⟨pullback.lift _ _ w, ⟨?_, ?_, pullback.lift_fst _ _ _⟩, ?_⟩
    · simp [left, pair]
    · simp [right, pair]
    · rintro h ⟨hl, hr, he⟩
      apply pullback.hom_ext
      · exact he.trans (pullback.lift_fst _ _ _).symm
      · exact (hp h hl hr).trans (pullback.lift_snd _ _ _).symm
  · rintro ⟨h, ⟨hl, hr, he⟩, _⟩
    rw [← he, ← hp h hl hr, Category.assoc, Category.assoc]
    exact congrArg (h ≫ ·) pullback.condition

variable (f : of B ⟶ of A) (r : of A ⟶ of B)

abbrev fixedEnds : sHom A B ⟶ sHom A A ⊗ sHom A A :=
  lift (eHomWhiskerLeft SSet A (show B ⟶ A from f)) (SSet.const (V A A (𝟙 A)))

/-- The comma simplicial set K(A,f) ↓ id_A. -/
abbrev fixedLeft := Limits.pullback (arrowEndpoints (sHom A A)) (fixedEnds f)

abbrev fixedArrow : fixedLeft f ⟶ (ihom Δ[1]).obj (sHom A A) := pullback.fst _ _
abbrev fixedRight : fixedLeft f ⟶ sHom A B := pullback.snd _ _

theorem iso_fixedRight [Quasicategory (sHom A A)] :
    quasicategoryIsofibrations (fixedRight f) :=
  quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (quasicategoryIsofibrations_arrowEndpoints _)

theorem fixed_quasi [Quasicategory (sHom A A)] [Quasicategory (sHom A B)] :
    Quasicategory (fixedLeft f) := by
  have := ((quasicategoryIsofibrations_iff _).mp (iso_fixedRight f)).1
  exact quasicategory_of_innerFibration (fixedRight f)

abbrev insert : sHom A B ⟶ sHom A B ⊗ sHom B A :=
  lift (𝟙 _) (SSet.const (V B A f))

theorem insert_ends : insert f ≫ endpoints B A = fixedEnds f := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [endpoints, fixedEnds, Category.assoc, CartesianMonoidalCategory.lift_fst]
    exact (post (𝟙 _) f).trans (Category.id_comp _)
  · simp [endpoints, fixedEnds]

theorem insert_square : IsPullback (insert f) (stdSimplex.isTerminalObj₀.from _)
    (snd (sHom A B) (sHom B A)) (SSet.const (V B A f)) := by
  refine IsPullback.mk' (by simp [insert]) ?_ ?_
  · intro T g h e _
    simpa [insert] using congrArg (· ≫ fst _ _) e
  · intro T a b h
    refine ⟨a ≫ fst _ _, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp [insert]
    · simp [insert, h]

/-- The first strict fiber, with both the right arrow and the original
arrow-object coordinate fixed by the embedding. -/
theorem left_fiber :
    ∃ j : fixedLeft f ⟶ obj B A,
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (left B A) (SSet.const (V B A f)) ∧
      j ≫ right B A = fixedRight f ∧ j ≫ arrow B A = fixedArrow f := by
  have s : IsPullback (fixedArrow f) (fixedRight f)
      (arrowEndpoints (sHom A A)) (insert f ≫ endpoints B A) := by
    rw [insert_ends]
    exact IsPullback.of_hasPullback _ _
  let t := IsPullback.of_hasPullback (arrowEndpoints (sHom A A)) (endpoints B A)
  have k := s.of_right' t
  have w := k.paste_vert (insert_square f)
  rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)] at w
  refine ⟨_, w, ?_, t.lift_fst _ _ _⟩
  rw [right, ← Category.assoc, show _ ≫ pair B A = _ from k.w]
  simp [insert]

abbrev vertexEnds : (Δ[0] : SSet.{v}) ⟶ sHom A A ⊗ sHom A A :=
  SSet.const (V A A (r ≫ f), V A A (𝟙 A))

theorem at_right : (SSet.const (V A B r) : (Δ[0] : SSet.{v}) ⟶ _) ≫ fixedEnds f =
    vertexEnds f r := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [fixedEnds, Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp,
      post_vertex r f]
    rfl
  · rw [fixedEnds, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
    rfl

abbrev representative : counitMappingFiber f r ⟶ (ihom Δ[1]).obj (sHom A A) :=
  pullback.fst (arrowEndpoints (sHom A A)) (vertexEnds f r)

private theorem strict :
    IsPullback (representative f r) (stdSimplex.isTerminalObj₀.from _)
      (arrowEndpoints (sHom A A)) (vertexEnds f r) := by
  erw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (pullback.snd (arrowEndpoints _) (vertexEnds f r))]
  exact IsPullback.of_hasPullback _ _

/-- Fixing the right arrow in K(A,f) ↓ id_A recovers the actual
representative space used by the model-comparison theorems. -/
theorem right_fiber :
    ∃ j : counitMappingFiber f r ⟶ fixedLeft f,
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (fixedRight f) (SSet.const (V A B r)) ∧
      j ≫ fixedArrow f = representative f r := by
  have s := strict f r
  rw [← at_right] at s
  let t := IsPullback.of_hasPullback (arrowEndpoints (sHom A A)) (fixedEnds f)
  exact ⟨_, s.of_right' t, t.lift_fst _ _ _⟩

/-- Simultaneous restriction to the pair agrees with successive restriction.
The equality is on the entire cylinder over every parameter. -/
theorem pair_fiber :
    ∃ j : counitMappingFiber f r ⟶ obj B A,
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (pair B A)
        (SSet.const (V A B r, V B A f)) ∧
      ∀ {T : SSet.{v}} (a : T ⟶ counitMappingFiber f r),
        uncurry (a ≫ j ≫ arrow B A) = (cylinderMappingFiberHomEquiv _ _ a).val := by
  have s := strict f r
  rw [← at_right, ← insert_ends, ← Category.assoc] at s
  have e : (SSet.const (V A B r) : (Δ[0] : SSet.{v}) ⟶ _) ≫ insert f =
      SSet.const (V A B r, V B A f) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [insert, Category.assoc, CartesianMonoidalCategory.lift_fst, Category.comp_id]
      rfl
    · rw [insert, Category.assoc, CartesianMonoidalCategory.lift_snd, SSet.comp_const]
      rfl
  rw [e] at s
  let t := IsPullback.of_hasPullback (arrowEndpoints (sHom A A)) (endpoints B A)
  refine ⟨_, s.of_right' t, fun a ↦ ?_⟩
  rw [cylinderMappingFiberHomEquiv_uncurry]
  exact congrArg (fun k ↦ uncurry (a ≫ k)) (t.lift_fst _ _ _)

/-- Embed fixed representatives into the varying comma object. -/
def includePair : counitMappingFiber f r ⟶ obj B A := (pair_fiber f r).choose

theorem includePair_square :
    IsPullback (includePair f r) (stdSimplex.isTerminalObj₀.from _) (pair B A)
      (SSet.const (V A B r, V B A f)) :=
  (pair_fiber f r).choose_spec.1

theorem includePair_pair :
    includePair f r ≫ pair B A = SSet.const (V A B r, V B A f) :=
  (includePair_square f r).w.trans (SSet.comp_const _ _)

theorem includePair_cylinder (a : T ⟶ counitMappingFiber f r) :
    uncurry (a ≫ includePair f r ≫ arrow B A) =
      (cylinderMappingFiberHomEquiv _ _ a).val :=
  (pair_fiber f r).choose_spec.2 a

/-- The two successive strict fiber inclusions compose to the simultaneous
one, independently of the choices of pullback witnesses. -/
theorem successive (j : fixedLeft f ⟶ obj B A)
    (k : counitMappingFiber f r ⟶ fixedLeft f)
    (jl : j ≫ left B A = SSet.const (V B A f))
    (jr : j ≫ right B A = fixedRight f) (ja : j ≫ arrow B A = fixedArrow f)
    (kr : k ≫ fixedRight f = SSet.const (V A B r)) (ka : k ≫ fixedArrow f = representative f r) :
    k ≫ j = includePair f r := by
  apply pullback.hom_ext
  · change (k ≫ j) ≫ arrow B A = includePair f r ≫ arrow B A
    rw [Category.assoc, ja, ka]
    have h := includePair_cylinder f r (𝟙 _)
    rw [Category.id_comp, cylinderMappingFiberHomEquiv_uncurry] at h
    erw [Category.id_comp] at h
    exact uncurry_injective h.symm
  · change (k ≫ j) ≫ pair B A = includePair f r ≫ pair B A
    rw [includePair_pair]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, show j ≫ pair B A ≫ fst _ _ = _ from jr, kr]
      rfl
    · rw [Category.assoc, Category.assoc, show j ≫ pair B A ≫ snd _ _ = _ from jl,
        SSet.comp_const]
      rfl

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)

private theorem ends_natural :
    endpoints B A ≫ (F.map A A ⊗ₘ F.map A A) =
      (F.map A B ⊗ₘ F.map B A) ≫ endpoints (F.obj B) (F.obj A) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
      endpoints, CartesianMonoidalCategory.lift_fst, Category.assoc, endpoints,
      CartesianMonoidalCategory.lift_fst]
    exact F.map_comp A B A
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
      endpoints, CartesianMonoidalCategory.lift_snd, Category.assoc, endpoints,
      CartesianMonoidalCategory.lift_snd, SSet.comp_const, SSet.const_comp]
    exact congrArg SSet.const (imageVertex F (𝟙 (of A)) ((mapEnriched F).map_id _))

/-- Apply the same enriched functor to both arrows and the varying counit. -/
def map (B A : C) : obj B A ⟶ obj (F.obj B) (F.obj A) :=
  pullback.lift (arrow B A ≫ (ihom Δ[1]).map (F.map A A))
    (pair B A ≫ (F.map A B ⊗ₘ F.map B A)) (by
      rw [Category.assoc, arrowEndpoints_postcomp, ← Category.assoc,
        show arrow B A ≫ arrowEndpoints (sHom A A) = pair B A ≫ endpoints B A from
          pullback.condition, Category.assoc, ends_natural, Category.assoc])

theorem map_arrow :
    map F B A ≫ arrow (F.obj B) (F.obj A) = arrow B A ≫ (ihom Δ[1]).map (F.map A A) :=
  pullback.lift_fst _ _ _

theorem map_pair :
    map F B A ≫ pair (F.obj B) (F.obj A) = pair B A ≫ (F.map A B ⊗ₘ F.map B A) :=
  pullback.lift_snd _ _ _

local notation "Ff" => CategoryTheory.Functor.obj (mapHom F B A) f
local notation "Fr" => CategoryTheory.Functor.obj (mapHom F A B) r

/-- On strict pair fibers the varying comparison gives exactly the
previously constructed map of counit representatives. -/
theorem includePair_map :
    includePair f r ≫ map F B A =
      counitMappingFiberMap F f r ≫ includePair Ff Fr := by
  apply pullback.hom_ext
  · change _ ≫ arrow (F.obj B) (F.obj A) = _ ≫ arrow (F.obj B) (F.obj A)
    rw [Category.assoc, Category.assoc, map_arrow]
    apply uncurry_injective
    rw [includePair_cylinder, ← Category.assoc, uncurry_natural_right]
    have he := counitMappingFiberMap_homEquiv F f r (𝟙 _)
    rw [Category.id_comp] at he
    have h := includePair_cylinder f r (𝟙 _)
    rw [Category.id_comp] at h
    exact (congrArg (· ≫ F.map A A) h).trans he.symm
  · change _ ≫ pair (F.obj B) (F.obj A) = _ ≫ pair (F.obj B) (F.obj A)
    rw [Category.assoc, Category.assoc, map_pair, ← Category.assoc,
      includePair_pair, includePair_pair]
    erw [SSet.comp_const, SSet.const_comp]
    have hf := imageVertex F f (a' := Ff) rfl
    have hr := imageVertex F r (a' := Fr) rfl
    exact congrArg SSet.const (Prod.ext hr hf)

end

end LeanFormalizations.InfinityCosmos.CounitComma
