module

public import LeanFormalizations.InfinityCosmos.PrescribedExtensionComparison
public import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence

import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Comparison of towers of prescribed extensions

[Directed Type Theory, Phase II 3a I, §4][dtt-cosmos] compares higher prescriptions
by free attachments and passage to inverse limits of fibrational towers. We prove
the limit comparison for countable towers whose successor stages are presented by
pullbacks of core restrictions. The shape and target may vary at each stage.
Riehl–Verity, [*Elements of ∞-Category Theory*, Proposition 6.2.8,
display (6.2.9)][elements] gives the individual restriction shape.

We use the Mathlib APIs below under the Apache-2.0 license.

* [Pullback map][mathlib-pullback] by Kim Morrison, Markus Himmel, Bhavik Mehta,
  Andrew Yang, Emily Riehl and Calle Sönne. Copyright (c) 2018 Kim Morrison.
* [Pullback isomorphism][mathlib-iso] by Kim Morrison, Joël Riou and Calle Sönne.
  Copyright (c) 2022 Kim Morrison.
* [Stability under base change][mathlib-base-change] by Andrew Yang and Joël Riou.
  Copyright (c) 2022 Andrew Yang.
* [Base change of right lifting properties][mathlib-rlp] by Jack McKoen and Joël Riou.
  Copyright (c) 2024 Jack McKoen.
* [Kan fibrations][mathlib-fibration] and [fibrant objects][mathlib-fibrant]
  by Joël Riou. Copyright (c) 2025 Joël Riou.
* [Preorder arrows][mathlib-preorder] by Stephen Morgan, Kim Morrison, Johannes Hölzl
  and Reid Barton. Copyright (c) 2017 Kim Morrison.
* [Limit map][mathlib-limit] by Reid Barton, Mario Carneiro, Kim Morrison and
  Floris van Doorn. Copyright (c) 2018 Kim Morrison.

[dtt-cosmos]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
[elements]: https://math.jhu.edu/~eriehl/elements.pdf#page=204
[mathlib-pullback]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L253-L269
[mathlib-iso]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L191-L207
[mathlib-base-change]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L105-L109
[mathlib-rlp]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L66-L70
[mathlib-fibration]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CategoryWithFibrations.lean#L83-L93
[mathlib-fibrant]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/ModelCategory/IsCofibrant.lean#L95-L100
[mathlib-preorder]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Preorder.lean#L64-L67
[mathlib-limit]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/HasLimits.lean#L236-L250
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- A successor comparison of extensions of prescribed diagrams. The second projections
in both pullback squares are the actual successor arrows of the towers. -/
structure PrescribedExtensionTowerStep {F G : ℕᵒᵖ ⥤ SSet.{u}} (g : F ⟶ G) (n : ℕ) where
  A : SSet.{u}
  B : SSet.{u}
  Q : SSet.{u}
  Q' : SSet.{u}
  i : A ⟶ B
  mono_i : Mono i
  quasicategory_Q : Q.Quasicategory
  quasicategory_Q' : Q'.Quasicategory
  m : Q ⟶ Q'
  hm : categoricalEquivalences m
  b : F.obj (op n) ⟶ extensionCore A Q
  b' : G.obj (op n) ⟶ extensionCore A Q'
  f : F.obj (op (n + 1)) ⟶ extensionCore B Q
  f' : G.obj (op (n + 1)) ⟶ extensionCore B Q'
  pullback_F : IsPullback f (F.map (homOfLE (Nat.le_add_right n 1)).op)
    (extensionCoreRestriction i Q) b
  pullback_G : IsPullback f' (G.map (homOfLE (Nat.le_add_right n 1)).op)
    (extensionCoreRestriction i Q') b'
  boundary_naturality : b ≫ extensionCorePostcomp A m = g.app (op n) ≫ b'
  full_naturality : f ≫ extensionCorePostcomp B m = g.app (op (n + 1)) ≫ f'

namespace PrescribedExtensionTowerStep

variable {F G : ℕᵒᵖ ⥤ SSet.{u}} {g : F ⟶ G} {n : ℕ} (d : PrescribedExtensionTowerStep g n)

/-- The canonical comparison of chosen pullbacks uses the preceding component of `g`
on the parameter and postcomposition with `m` on the full diagram. -/
noncomputable abbrev pullbackMap : prescribedExtensions d.i d.b ⟶ prescribedExtensions d.i d.b' :=
  pullback.map (extensionCoreRestriction d.i d.Q) d.b (extensionCoreRestriction d.i d.Q') d.b'
    (extensionCorePostcomp d.B d.m) (g.app (op n)) (extensionCorePostcomp d.A d.m)
    (extensionCoreRestriction_naturality d.i d.m) d.boundary_naturality

/-- The actual successor component agrees with the canonical comparison under the
isomorphisms from the specified pullback squares. -/
theorem isoPullback_naturality :
    d.pullback_F.isoPullback.hom ≫ d.pullbackMap =
      g.app (op (n + 1)) ≫ d.pullback_G.isoPullback.hom := by
  apply pullback.hom_ext
  · simpa only [pullbackMap, Category.assoc, pullback.lift_fst,
      IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc] using d.full_naturality
  · simpa only [pullbackMap, Category.assoc, pullback.lift_snd,
      IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd_assoc] using
      g.naturality ((homOfLE (Nat.le_add_right n 1)).op)

include d

/-- The source successor arrow is a Kan fibration, by the specified pullback square. -/
theorem fibration_F : Fibration (F.map (homOfLE (Nat.le_add_right n 1)).op) := by
  let : Mono d.i := d.mono_i
  let : d.Q.Quasicategory := d.quasicategory_Q
  exact (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback
    d.pullback_F ((modelCategoryQuillen.fibration_iff _).1 (fibration_extensionCoreRestriction _ _)))

/-- The target successor arrow is a Kan fibration, by the specified pullback square. -/
theorem fibration_G : Fibration (G.map (homOfLE (Nat.le_add_right n 1)).op) := by
  let : Mono d.i := d.mono_i
  let : d.Q'.Quasicategory := d.quasicategory_Q'
  exact (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback
    d.pullback_G ((modelCategoryQuillen.fibration_iff _).1 (fibration_extensionCoreRestriction _ _)))

/-- A simplicial homotopy equivalence at the preceding Kan stages induces one on the
actual successor stages of the prescribed extension towers. -/
theorem hasSimplicialHomotopyInverse_app [(F.obj (op n)).KanComplex]
    [(G.obj (op n)).KanComplex] (hg : HasSimplicialHomotopyInverse (g.app (op n))) :
    HasSimplicialHomotopyInverse (g.app (op (n + 1))) := by
  let : Mono d.i := d.mono_i
  let : d.Q.Quasicategory := d.quasicategory_Q
  let : d.Q'.Quasicategory := d.quasicategory_Q'
  let : (extensionCore d.A d.Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore d.B d.Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore d.A d.Q').KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore d.B d.Q').KanComplex := kanComplex_equivalenceCore _
  let : Fibration (extensionCoreRestriction d.i d.Q) := fibration_extensionCoreRestriction _ _
  let : Fibration (extensionCoreRestriction d.i d.Q') := fibration_extensionCoreRestriction _ _
  have hmap : HasSimplicialHomotopyInverse d.pullbackMap :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (g.app (op n))
      (extensionCorePostcomp d.B d.m) (extensionCorePostcomp d.A d.m)
      d.boundary_naturality.symm (extensionCoreRestriction_naturality d.i d.m).symm hg
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (d.hm.ihom_map d.B))
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (d.hm.ihom_map d.A))
  let : Fibration (F.map (homOfLE (Nat.le_add_right n 1)).op) := d.fibration_F
  let : Fibration (G.map (homOfLE (Nat.le_add_right n 1)).op) := d.fibration_G
  let : Fibration (pullback.snd (extensionCoreRestriction d.i d.Q) d.b) :=
    kanFibration_pullback_snd _ _
  let : Fibration (pullback.snd (extensionCoreRestriction d.i d.Q') d.b') :=
    kanFibration_pullback_snd _ _
  let : (F.obj (op (n + 1))).KanComplex :=
    isFibrant_of_fibration (F.map (homOfLE (Nat.le_add_right n 1)).op)
  let : (G.obj (op (n + 1))).KanComplex :=
    isFibrant_of_fibration (G.map (homOfLE (Nat.le_add_right n 1)).op)
  let : (prescribedExtensions d.i d.b).KanComplex := isFibrant_of_fibration (pullback.snd _ d.b)
  let : (prescribedExtensions d.i d.b').KanComplex := isFibrant_of_fibration (pullback.snd _ d.b')
  let e := d.pullback_F.isoPullback
  let e' := d.pullback_G.isoPullback
  refine hasSimplicialHomotopyInverse_of_iso_square d.pullbackMap _ e.inv e'.inv ?_ hmap
  simpa [e, e', Category.assoc] using
    congrArg (fun k => e.inv ≫ k ≫ e'.inv) d.isoPullback_naturality

end PrescribedExtensionTowerStep

/-- Fibrational towers over Kan complexes compare by a simplicial homotopy equivalence
on limits when the comparison is a homotopy equivalence at the initial stage and
preserves this property at each successor stage. -/
theorem hasSimplicialHomotopyInverse_limMap_of_kanTowerSteps
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (g : F ⟶ G)
    (hF₀ : (F.obj (op 0)).KanComplex) (hG₀ : (G.obj (op 0)).KanComplex)
    (hF : ∀ n, Fibration (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (hG : ∀ n, Fibration (G.map (homOfLE (Nat.le_add_right n 1)).op))
    (hg₀ : HasSimplicialHomotopyInverse (g.app (op 0)))
    (step : ∀ n, [(F.obj (op n)).KanComplex] → [(G.obj (op n)).KanComplex] →
      HasSimplicialHomotopyInverse (g.app (op n)) →
      HasSimplicialHomotopyInverse (g.app (op (n + 1)))) :
    HasSimplicialHomotopyInverse (limMap g) := by
  have kan (T : ℕᵒᵖ ⥤ SSet.{u}) (hT₀ : (T.obj (op 0)).KanComplex)
      (hT : ∀ n, Fibration (T.map (homOfLE (Nat.le_add_right n 1)).op))
      (n : ℕ) : (T.obj (op n)).KanComplex := by
    induction n with
    | zero => exact hT₀
    | succ n ih =>
      let : (T.obj (op n)).KanComplex := ih
      let : Fibration (T.map (homOfLE (Nat.le_add_right n 1)).op) := hT n
      exact isFibrant_of_fibration (T.map (homOfLE (Nat.le_add_right n 1)).op)
  refine hasSimplicialHomotopyInverse_limMap_of_kanTowers g
    (kan F hF₀ hF) (kan G hG₀ hG) hF hG ?_
  intro n
  induction n with
  | zero => exact hg₀
  | succ n ih =>
    let : (F.obj (op n)).KanComplex := kan F hF₀ hF n
    let : (G.obj (op n)).KanComplex := kan G hG₀ hG n
    exact step n ih

/-- Countable towers of prescribed extensions compare by a simplicial homotopy
equivalence on their inverse limits when the initial stages are Kan and their
comparison has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_limMap_of_prescribedExtensionTowers
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (g : F ⟶ G) (step : ∀ n, PrescribedExtensionTowerStep g n)
    (hF₀ : (F.obj (op 0)).KanComplex) (hG₀ : (G.obj (op 0)).KanComplex)
    (hg₀ : HasSimplicialHomotopyInverse (g.app (op 0))) :
    HasSimplicialHomotopyInverse (limMap g) :=
  hasSimplicialHomotopyInverse_limMap_of_kanTowerSteps g hF₀ hG₀
    (fun n => (step n).fibration_F) (fun n => (step n).fibration_G) hg₀
    (fun n => (step n).hasSimplicialHomotopyInverse_app)

end LeanFormalizations.Quasicategories
