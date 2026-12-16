module

import LeanFormalizations.InfinityCosmos.RelativePrescribedExtensionTowers
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Two fillers at every level of a relative tower

At each step we prescribe the same boundary for a pair of fillers. The first
new filler determines the next prescription. For the edge example we repeat
its target at both endpoints of the next pair. The comparison of fibers is
tested on the coherent nerve. When the next prescription factors through the
attaching mono, we construct a point in the limiting fiber from a single
initial filler and prove the converse.

Mathlib APIs used under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Inverse sequences][sequence] by Joël Riou, copyright (c) 2024 Joël Riou.
* [Limit projections and lifts][limits] by Reid Barton, Mario Carneiro,
  Kim Morrison and Floris van Doorn, copyright (c) 2018 Kim Morrison.
* [Product projections and lifts][products] and [product maps][maps] by
  Kim Morrison and Bhavik Mehta, copyright (c) 2018 Kim Morrison.
* [Pullbacks][pullback] by Kim Morrison, Markus Himmel, Bhavik Mehta,
  Andrew Yang, Emily Riehl and Calle Sönne, copyright (c) 2018 Kim Morrison.
* [Pullback squares][square] by Kim Morrison, Joël Riou and Calle Sönne,
  copyright (c) 2022 Kim Morrison.
* [Precomposition][pre] by Kim Morrison, Bhavik Mehta, Daniel Carranza and
  Joël Riou, copyright (c) 2020 Kim Morrison.
* [Simplex boundaries][boundary] by Johan Commelin, Kim Morrison and Adam Topaz,
  copyright (c) 2021 Kim Morrison.
* [Faces][face] by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou,
  copyright (c) 2021 Kim Morrison.

[sequence]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/OfSequence.lean#L154-L185
[limits]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/HasLimits.lean#L207-L234
[products]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L156-L200
[maps]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L257-L279
[pullback]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L135-L181
[square]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L152-L154
[pre]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L276-L281
[boundary]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L38-L44
[face]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L243-L248
-/

open CategoryTheory Limits Opposite SSet SimplicialCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.RelativePrescribedExtensionTowersTests

open Quasicategories CompleteSegalSpaces

noncomputable section

variable {A B Q R : SSet.{0}}

private structure Stage (A : SSet.{0}) (m : Q ⟶ R) where
  X : SSet.{0}
  Y : SSet.{0}
  g : X ⟶ Y
  b : X ⟶ extensionCore A Q
  c : Y ⟶ extensionCore A R
  w : b ≫ extensionCorePostcomp A m = g ≫ c

private abbrev twice {D : Sort*} (x : D) (_ : Bool) := x

variable (i k : A ⟶ B) (m : Q ⟶ R)

private abbrev restrictPair (Q : SSet.{0}) :=
  simultaneousExtensionCoreRestriction (A := twice A) (B := twice B) (twice i) (twice Q)

private abbrev project {T : SSet.{0}} (b : T ⟶ extensionCore A Q) (j : Bool) :=
  pullback.fst (restrictPair i Q) (Pi.lift (twice b)) ≫ Pi.π _ j

private abbrev pairMap (s : Stage A m) :=
  simultaneousPrescribedExtensionMap (A := twice A) (B := twice B)
    (Q := twice Q) (Q' := twice R) (twice i) (twice m) s.g (twice s.b) (twice s.c) (twice s.w)

private theorem pairMap_project (s : Stage A m) (j : Bool) :
    pairMap i m s ≫ project i s.c j = project i s.b j ≫ extensionCorePostcomp B m := by
  simp only [pairMap, project, simultaneousPrescribedExtensionMap_fst_π, Category.assoc]

/-- Add a pair of fillers. Restrict the first new filler along `k` for the next boundary. -/
private def advance (s : Stage A m) : Stage A m where
  X := pullback (restrictPair i Q) (Pi.lift (twice s.b))
  Y := pullback (restrictPair i R) (Pi.lift (twice s.c))
  g := pairMap i m s
  b := project i s.b false ≫ extensionCoreRestriction k Q
  c := project i s.c false ≫ extensionCoreRestriction k R
  w := by rw [Category.assoc, extensionCoreRestriction_naturality, ← Category.assoc,
    ← pairMap_project, Category.assoc]

private def stages : ℕ → Stage A m
  | 0 => ⟨_, _, extensionCorePostcomp A m, 𝟙 _, 𝟙 _, by simp⟩
  | n + 1 => advance i k m (stages n)

private def sourceTower : ℕᵒᵖ ⥤ SSet.{0} :=
  Functor.ofOpSequence (X := fun n => (stages i k m n).X)
    (fun n => pullback.snd (restrictPair i Q) (Pi.lift (twice (stages i k m n).b)))

private def targetTower : ℕᵒᵖ ⥤ SSet.{0} :=
  Functor.ofOpSequence (X := fun n => (stages i k m n).Y)
    (fun n => pullback.snd (restrictPair i R) (Pi.lift (twice (stages i k m n).c)))

private theorem source_map (n : ℕ) :
    (sourceTower i k m).map (homOfLE (Nat.le_succ n)).op =
      pullback.snd (restrictPair i Q) (Pi.lift (twice (stages i k m n).b)) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

private theorem target_map (n : ℕ) :
    (targetTower i k m).map (homOfLE (Nat.le_succ n)).op =
      pullback.snd (restrictPair i R) (Pi.lift (twice (stages i k m n).c)) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

private def towerMap : sourceTower i k m ⟶ targetTower i k m :=
  NatTrans.ofOpSequence (fun n => (stages i k m n).g) (by
    intro n
    rw [source_map, target_map]
    exact (simultaneousPrescribedExtensionMap_snd (A := twice A) (B := twice B)
      (Q := twice Q) (Q' := twice R) (twice i) (twice m) (stages i k m n).g
      (twice (stages i k m n).b) (twice (stages i k m n).c) (twice (stages i k m n).w)).symm)

private theorem pairPullback {T : SSet.{0}} (b : T ⟶ extensionCore A Q) :
    IsPullback (Pi.lift (project i b))
      (pullback.snd (restrictPair i Q) (Pi.lift (twice b))) (restrictPair i Q)
      (Pi.lift (twice b)) := by
  have h : Pi.lift (project i b) = pullback.fst (restrictPair i Q) (Pi.lift (twice b)) := by
    apply Pi.hom_ext
    intro j
    exact Pi.lift_comp_π _ _
  rw [h]
  exact IsPullback.of_hasPullback _ _

/-- A filler of the first boundary supplies an actual point of the relative limit when
the next boundary is obtained by restricting along `i ≫ t`. Repeat both copies, each
time precomposing the previous filler with `t`. -/
theorem liftInitial (t : B ⟶ B) (a : (Δ[0] : SSet.{0}) ⟶ extensionCore A Q)
    (v : (Δ[0] : SSet.{0}) ⟶ extensionCore B Q) (hv : v ≫ extensionCoreRestriction i Q = a) :
    Nonempty ((Δ[0] : SSet.{0}) ⟶
      pullback (limit.π (sourceTower i (i ≫ t) m) (op 0)) a) := by
  let e : ℕ → ((Δ[0] : SSet.{0}) ⟶ extensionCore B Q) :=
    Nat.rec v (fun _ x => x ≫ extensionCoreRestriction t Q)
  have he (n : ℕ) :
      e (n + 1) ≫ extensionCoreRestriction i Q = e n ≫ extensionCoreRestriction (i ≫ t) Q := by
    have h : extensionCoreRestriction t Q ≫ extensionCoreRestriction i Q =
        extensionCoreRestriction (i ≫ t) Q := by
      change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
        equivalenceCoreFunctor.map _
      rw [← Functor.map_comp, MonoidalClosed.pre_map, NatTrans.comp_app]
    change (e n ≫ extensionCoreRestriction t Q) ≫ extensionCoreRestriction i Q = _
    rw [Category.assoc, h]
  let s := stages i (i ≫ t) m
  let W (n : ℕ) := {p : (Δ[0] : SSet.{0}) ⟶ (s n).X //
    p ≫ (s n).b = e n ≫ extensionCoreRestriction i Q}
  let start : W 0 := ⟨a, by change a ≫ 𝟙 _ = v ≫ _; rw [Category.comp_id, hv]⟩
  let F := sourceTower i (i ≫ t) m
  let next (n : ℕ) (x : W n) :
      {y : W (n+1) // y.val ≫ F.map (homOfLE (Nat.le_succ n)).op = x.val} := by
    have hw : Pi.lift (twice (e n)) ≫ restrictPair i Q = x.val ≫ Pi.lift (twice (s n).b) := by
      apply Pi.hom_ext
      intro j
      simp only [restrictPair, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π,
        Pi.lift_comp_π_assoc]
      exact x.property.symm
    let y := pullback.lift (Pi.lift (twice (e n))) x.val hw
    refine ⟨⟨y, ?_⟩, ?_⟩
    · change y ≫ project i (s n).b false ≫ extensionCoreRestriction (i ≫ t) Q = _
      rw [he, ← Category.assoc]
      have hy : y ≫ project i (s n).b false = e n := by
        simp [y, project, twice]
      rw [hy]
    · unfold F
      rw [source_map]
      exact pullback.lift_snd _ _ _
  let w : ∀ n, W n := Nat.rec start (fun n x => (next n x).val)
  let c : Cone F := ⟨Δ[0], NatTrans.ofOpSequence (fun n => (w n).val) (by
    intro n
    change 𝟙 _ ≫ (w n).val = (w (n+1)).val ≫ F.map (homOfLE (Nat.le_succ n)).op
    rw [Category.id_comp]
    exact (next n (w n)).property.symm)⟩
  refine ⟨pullback.lift (limit.lift F c) (𝟙 _) ?_⟩
  exact (limit.lift_π c (op 0)).trans (Category.id_comp a).symm

/-- A point in the fiber really must fill the given initial boundary. -/
theorem fiberInhabited_iff (t : B ⟶ B) (a : (Δ[0] : SSet.{0}) ⟶ extensionCore A Q) :
    Nonempty ((Δ[0] : SSet.{0}) ⟶
      pullback (limit.π (sourceTower i (i ≫ t) m) (op 0)) a) ↔
      ∃ v : (Δ[0] : SSet.{0}) ⟶ extensionCore B Q, v ≫ extensionCoreRestriction i Q = a := by
  refine ⟨?_, fun ⟨v, hv⟩ => liftInitial i m t a v hv⟩
  rintro ⟨p⟩
  let F := sourceTower i (i ≫ t) m
  let x := p ≫ pullback.fst (limit.π F (op 0)) a
  have hx : x ≫ limit.π F (op 0) = a := by
    unfold x
    erw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (p ≫ pullback.snd _ _) (𝟙 _), Category.id_comp]
  let b := 𝟙 (extensionCore A Q)
  have h : project i b false ≫ extensionCoreRestriction i Q =
      pullback.snd (restrictPair i Q) (Pi.lift (twice b)) := by
    have hp := congrArg (fun f => f ≫ Pi.π (twice (extensionCore A Q)) false)
      (pullback.condition (f := restrictPair i Q) (g := Pi.lift (twice b)))
    simpa only [project, restrictPair, Category.assoc, Limits.Pi.map_π,
      Pi.lift_comp_π, twice, b, Category.comp_id] using hp
  have h₁ : (limit.π F (op 1) ≫ project i b false) ≫ extensionCoreRestriction i Q =
      limit.π F (op 0) := by
    erw [Category.assoc, h]
    have hw := limit.w (sourceTower i (i ≫ t) m) (homOfLE (Nat.le_succ 0)).op
    rw [source_map] at hw
    exact hw
  exact ⟨x ≫ limit.π F (op 1) ≫ project i b false, by erw [Category.assoc, h₁, hx]⟩

variable [Mono i] [Q.Quasicategory] [R.Quasicategory]

private def step (hm : categoricalEquivalences m) (n : ℕ) :
    SimultaneousPrescribedExtensionTowerStep (towerMap i k m) n where
  J := Bool
  A := twice A
  B := twice B
  Q := twice Q
  Q' := twice R
  i := twice i
  mono_i := fun _ => inferInstance
  quasicategory_Q := fun _ => inferInstance
  quasicategory_Q' := fun _ => inferInstance
  m := twice m
  hm := twice hm
  b := twice (stages i k m n).b
  b' := twice (stages i k m n).c
  f := project i (stages i k m n).b
  f' := project i (stages i k m n).c
  pullback_F := by rw [source_map]; exact pairPullback i _
  pullback_G := by rw [target_map]; exact pairPullback i _
  boundary_naturality := twice (stages i k m n).w
  full_naturality := fun j => (pairMap_project i m (stages i k m n) j).symm

/-- The comparison over one prescribed initial boundary also acts on all later pairs. -/
theorem comparePairs (hm : categoricalEquivalences m)
    (a : (Δ[0] : SSet.{0}) ⟶ extensionCore A Q) :
    HasSimplicialHomotopyInverse (relativePrescribedExtensionTowerMap
      (towerMap i k m) (𝟙 Δ[0]) a (a ≫ extensionCorePostcomp A m) (by
        rw [Category.id_comp]; rfl)) :=
  hasSimplicialHomotopyInverse_relativePrescribedExtensionTowerMap_point (towerMap i k m)
    (step i k m hm) (kanComplex_equivalenceCore ((ihom A).obj Q))
    (kanComplex_equivalenceCore ((ihom A).obj R))
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.ihom_map A)) a

private abbrev ends := (boundary.{0} 1).ι

/-- The next pair consists of loops based at the target of the first new edge. -/
private abbrev repeatTarget : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  ends ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 0

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- Compare the point fibers of the iterated pair construction on an actual hom
under the coherent nerve. -/
theorem nervePairs (U V : QCat.{0})
    (a : (Δ[0] : SSet.{0}) ⟶ extensionCore ∂Δ[1] (sHom U V)) :
    let f := coherentNerveCosmologicalFunctor.enriched.map U V
    HasSimplicialHomotopyInverse (relativePrescribedExtensionTowerMap
      (towerMap ends repeatTarget f) (𝟙 Δ[0]) a (a ≫ extensionCorePostcomp ∂Δ[1] f) (by
        rw [Category.id_comp]; rfl)) := by
  let : Quasicategory (sHom U V) := quasicategoryInfinityCosmos.functorSpaceQuasicategory U V
  let : Quasicategory (sHom (coherentNerveCosmologicalFunctor.enriched.obj U)
      (coherentNerveCosmologicalFunctor.enriched.obj V)) :=
    completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory _ _
  exact comparePairs ends repeatTarget _
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V) a

end

end LeanFormalizations.RelativePrescribedExtensionTowersTests
