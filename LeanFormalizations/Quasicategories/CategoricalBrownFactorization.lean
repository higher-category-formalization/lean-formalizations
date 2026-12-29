module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.Comma.Over.Basic

import LeanFormalizations.Quasicategories.BoundaryFactorization
import LeanFormalizations.Quasicategories.CategoricalAnodyneSequential
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Brown factorization under a simplicial diagram

For [HTT Proposition 1.2.9.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
we will apply a functor out of the undercategory of a fixed diagram shape.
Factor the graph of an equivalence between quasicategories using the inner horn
inclusions and the source of the coherent interval. The right lifting property
of both projections reduces functorial invariance to trivial fibrations, without
changing the base diagram. Here categorical equivalence uses restriction into
all quasicategories. Comparison with the enriched realization definition of
HTT 1.1.5.14 is a separate problem.

The finite-presentability argument adapts
[Mathlib's inner horn proof](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/Basic.lean#L79-L90)
by Jack McKoen and Joël Riou (copyright 2026 Jack McKoen).
The graph argument follows
[Mathlib's Brown lemma](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/ModelCategory/BrownLemma.lean#L90-L130)
by Joël Riou (copyright 2025 Joël Riou), here in the categorical lifting classes.
Both are licensed under Apache-2.0, reproduced in `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty
open scoped Simplicial

universe u

namespace SSet

open LeanFormalizations.Quasicategories

/-- The inner horn inclusions together with the source of the coherent isomorphism. -/
abbrev isofibrationTests : MorphismProperty SSet.{u} :=
  innerHornInclusions ⊔ ofHoms (fun _ : Unit ↦ coherentIso.sourceInclusion.{u})

/-- The two families of generators test exactly the quasicategory isofibrations. -/
theorem rlp_isofibrationTests :
    isofibrationTests.{u}.rlp = quasicategoryIsofibrations.{u} := by
  ext A B p
  rw [quasicategoryIsofibrations_iff, innerFibration_iff]
  constructor
  · intro hp
    exact ⟨fun _ _ i hi ↦ hp i (Or.inl hi), hp _ (Or.inr ⟨()⟩)⟩
  · intro hp X Y i hi
    rcases hi with hi | hi
    · exact hp.1 i hi
    · obtain ⟨j⟩ := hi
      exact hp.2

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

private theorem small_isofibrationTests : IsSmall.{u} isofibrationTests.{u} := by
  let T : Bool → MorphismProperty SSet.{u} := fun b ↦
    if b then innerHornInclusions else ofHoms (fun _ : Unit ↦ coherentIso.sourceInclusion)
  have h : ∀ b, IsSmall.{u} (T b) := by
    intro b
    cases b
    · exact isSmall_ofHoms _
    · exact inferInstanceAs (IsSmall.{u} innerHornInclusions.{u})
  have hT : isofibrationTests.{u} = iSup T := by
    ext A B f
    simp only [isofibrationTests, sup_iff, iSup_iff, Bool.exists_bool, T, ↓reduceIte,
      Bool.false_eq_true, or_comm]
  rw [hT]
  exact isSmall_iSup.{u} T

/-- Every simplicial map factors functorially into a map with the left
lifting property against all quasicategory isofibrations followed by a
quasicategory isofibration. -/
instance hasFunctorialFactorization_quasicategoryIsofibrations :
    HasFunctorialFactorization quasicategoryIsofibrations.{u}.llp
      quasicategoryIsofibrations.{u} := by
  have presentable : IsCardinalForSmallObjectArgument isofibrationTests.{u} Cardinal.aleph0.{u} :=
    { isSmall := small_isofibrationTests
      preservesColimit {A B X Y} i hi f hf := by
        have : IsFinitelyPresentable.{u} A := by
          rcases hi with hi | hi
          · simp only [innerHornInclusions_eq_iSup, iSup_iff] at hi
            obtain ⟨n, ⟨j⟩⟩ := hi
            infer_instance
          · obtain ⟨j⟩ := hi
            infer_instance
        infer_instance }
  have : HasSmallObjectArgument.{u} isofibrationTests.{u} :=
    ⟨.aleph0, inferInstance, inferInstance, presentable⟩
  rw [← rlp_isofibrationTests]
  infer_instance

/-- Left lifting against every isofibration implies both monicity and
the categorical-equivalence test, for arbitrary simplicial sets. -/
theorem quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions :
    quasicategoryIsofibrations.{u}.llp ≤ categoricalAnodyneExtensions.{u} := by
  intro A B i hi
  constructor
  · have h : (monomorphisms SSet.{u}).rlp ≤ quasicategoryIsofibrations := by
      rw [← categoricalFibrations_inf_categoricalEquivalences]
      exact le_trans inf_le_left categoricalFibrations_le_quasicategoryIsofibrations
    have mono := antitone_llp h i hi
    rwa [rlp_monomorphisms, boundary_rlp_llp_eq_monomorphisms] at mono
  · intro Q hQ
    apply bijective_hoIsoClasses_of_rlp_monomorphisms
    intro K L k hk
    let : Mono k := hk
    exact hasLiftingProperty_pre_swap k i (hi _ (quasicategoryIsofibrations_pre_of_mono k Q))

private theorem trivial_of_isofibration_of_comp
    {A P B : SSet.{u}} [B.Quasicategory] {i : A ⟶ P} (hi : categoricalEquivalences i)
    (p : P ⟶ B) (hp : quasicategoryIsofibrations p) (h : categoricalEquivalences (i ≫ p)) :
    (monomorphisms SSet).rlp p := by
  rw [← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨categoricalFibrations_of_quasicategoryIsofibrations hp,
    categoricalEquivalences.of_precomp i p hi h⟩

/-- A categorical equivalence of quasicategories is the composite of a
section of one trivial fibration and another trivial fibration. The two
projections lift against every simplicial monomorphism. -/
theorem categoricalEquivalences.exists_brownFactorization
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {q : C ⟶ D}
    (hq : categoricalEquivalences q) :
    ∃ (P : SSet.{u}) (_ : P.Quasicategory) (s : C ⟶ P) (r : P ⟶ C) (t : P ⟶ D),
      s ≫ r = 𝟙 C ∧ s ≫ t = q ∧
      (monomorphisms SSet).rlp r ∧ (monomorphisms SSet).rlp t := by
  let d := factorizationData quasicategoryIsofibrations.llp quasicategoryIsofibrations
    (prod.lift (𝟙 C) q)
  have hi := (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions _ d.hi).2
  let r := d.p ≫ prod.fst
  let t := d.p ≫ prod.snd
  have hr : d.i ≫ r = 𝟙 C := by rw [← Category.assoc, d.fac, prod.lift_fst]
  have ht : d.i ≫ t = q := by rw [← Category.assoc, d.fac, prod.lift_snd]
  have fr : quasicategoryIsofibrations r :=
    quasicategoryIsofibrations.comp_mem _ _ d.hp
      (quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' C D).flip
        (quasicategoryIsofibrations_terminal_from D))
  have ft : quasicategoryIsofibrations t :=
    quasicategoryIsofibrations.comp_mem _ _ d.hp
      (quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' C D)
        (quasicategoryIsofibrations_terminal_from C))
  refine ⟨d.Z, ?_, d.i, r, t, hr, ht, trivial_of_isofibration_of_comp hi r fr ?_,
    trivial_of_isofibration_of_comp hi t ft ?_⟩
  · let : InnerFibration r := ((quasicategoryIsofibrations_iff r).1 fr).1
    exact quasicategory_of_innerFibration r
  · rw [hr]
    exact categoricalEquivalences.id_mem _
  · rwa [ht]

/-- Brown's lemma for diagrams in quasicategories. The functor need only send
maps of diagrams with the right lifting property against all monomorphisms
to categorical equivalences. The shape itself is arbitrary. -/
theorem categoricalEquivalences_map_under
    {K : SSet.{u}} (F : Under K ⥤ SSet.{u})
    (hF : ∀ {A B : Under K} [A.right.Quasicategory] [B.right.Quasicategory] (g : A ⟶ B),
      (monomorphisms SSet).rlp g.right → categoricalEquivalences (F.map g))
    {A B : Under K} [A.right.Quasicategory] [B.right.Quasicategory] (f : A ⟶ B)
    (hf : categoricalEquivalences f.right) : categoricalEquivalences (F.map f) := by
  obtain ⟨P, hP, s, r, t, sr, st, hr, ht⟩ := hf.exists_brownFactorization
  let X := Under.mk (A.hom ≫ s)
  let : X.right.Quasicategory := hP
  let a : A ⟶ X := Under.homMk s rfl
  let b : X ⟶ A := Under.homMk r (by
    change (A.hom ≫ s) ≫ r = A.hom
    rw [Category.assoc, sr, Category.comp_id])
  let c : X ⟶ B := Under.homMk t (by
    change (A.hom ≫ s) ≫ t = B.hom
    rw [Category.assoc, st, Under.w])
  have ab : a ≫ b = 𝟙 A := by
    ext : 1
    exact sr
  have ac : a ≫ c = f := by
    ext : 1
    exact st
  have ha : categoricalEquivalences (F.map a) := by
    apply categoricalEquivalences.of_postcomp (F.map a) (F.map b) (hF b hr)
    rw [← F.map_comp, ab, F.map_id]
    exact categoricalEquivalences.id_mem _
  rw [← ac, F.map_comp]
  exact categoricalEquivalences.comp_mem _ _ ha (hF c ht)

end SSet
