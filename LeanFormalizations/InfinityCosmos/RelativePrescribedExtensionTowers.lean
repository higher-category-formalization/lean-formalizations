module

public import LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions

import LeanFormalizations.InfinityCosmos.PrescribedExtensionTowers
import LeanFormalizations.InfinityCosmos.QuasicategoryTowers
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# Relative comparison of towers of prescribed extensions

[Directed Type Theory, Phase II 3a I, §4][dtt-cosmos] passes from free attachments
through products and inverse limits to a comparison over prescribed data.
We realize this step for countable towers presented by pullbacks of products
of core restrictions, with possibly different families at each successor.
The shape of the stage restriction comes from Riehl–Verity,
[*Elements of ∞-Category Theory*, Proposition 6.2.8(i)–(ii), display (6.2.9)][elements].

Both inverse limit projections to stage zero are Kan fibrations.
The actual pullbacks along compatible maps from Kan parameters thus compute
homotopy pullbacks, and a simplicial homotopy equivalence of parameters
induces a simplicial homotopy equivalence between them.

Mathlib APIs used under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Product projections and lifts][product] and [product maps][product-map]
  by Kim Morrison and Bhavik Mehta, copyright (c) 2018 Kim Morrison.
* [Pullback maps][pullback] by Kim Morrison, Markus Himmel, Bhavik Mehta,
  Andrew Yang, Emily Riehl and Calle Sönne, copyright (c) 2018 Kim Morrison.
* [Pullback isomorphisms][pullback-iso] by Kim Morrison, Joël Riou and Calle Sönne,
  copyright (c) 2022 Kim Morrison.
* [Base change of right lifting properties][rlp] by Jack McKoen and Joël Riou,
  copyright (c) 2024 Jack McKoen.
* [Kan fibrations][fibration] and [fibrant objects][fibrant] by Joël Riou,
  copyright (c) 2025 Joël Riou.
* [Simplicial homotopies][homotopy] by Joël Riou, copyright (c) 2026 Joël Riou.
* [Preorder arrows][preorder] by Stephen Morgan, Kim Morrison, Johannes Hölzl
  and Reid Barton, copyright (c) 2017 Kim Morrison.
* [Limit maps][limit] by Reid Barton, Mario Carneiro, Kim Morrison and
  Floris van Doorn, copyright (c) 2018 Kim Morrison.

[dtt-cosmos]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
[elements]: https://math.jhu.edu/~eriehl/elements.pdf#page=204
[product]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L156-L200
[product-map]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L257-L279
[pullback]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L253-L270
[pullback-iso]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L191-L207
[rlp]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L66-L70
[fibration]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CategoryWithFibrations.lean#L83-L93
[fibrant]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/ModelCategory/IsCofibrant.lean#L95-L100
[homotopy]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Homotopy.lean#L47-L63
[preorder]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Preorder.lean#L64-L67
[limit]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/HasLimits.lean#L236-L250
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- A successor step of two towers of extensions by a small family of simplicial
monomorphisms. The pullback squares specify the actual tower transition maps.
The data and the family may vary with the stage. -/
structure SimultaneousPrescribedExtensionTowerStep {F G : ℕᵒᵖ ⥤ SSet.{u}}
    (g : F ⟶ G) (n : ℕ) where
  J : Type u
  A : J → SSet.{u}
  B : J → SSet.{u}
  Q : J → SSet.{u}
  Q' : J → SSet.{u}
  i : ∀ j, A j ⟶ B j
  mono_i : ∀ j, Mono (i j)
  quasicategory_Q : ∀ j, (Q j).Quasicategory
  quasicategory_Q' : ∀ j, (Q' j).Quasicategory
  m : ∀ j, Q j ⟶ Q' j
  hm : ∀ j, categoricalEquivalences (m j)
  b : ∀ j, F.obj (op n) ⟶ extensionCore (A j) (Q j)
  b' : ∀ j, G.obj (op n) ⟶ extensionCore (A j) (Q' j)
  f : ∀ j, F.obj (op (n + 1)) ⟶ extensionCore (B j) (Q j)
  f' : ∀ j, G.obj (op (n + 1)) ⟶ extensionCore (B j) (Q' j)
  pullback_F : IsPullback (Pi.lift f) (F.map (homOfLE (Nat.le_add_right n 1)).op)
    (simultaneousExtensionCoreRestriction i Q) (Pi.lift b)
  pullback_G : IsPullback (Pi.lift f') (G.map (homOfLE (Nat.le_add_right n 1)).op)
    (simultaneousExtensionCoreRestriction i Q') (Pi.lift b')
  boundary_naturality : ∀ j,
    b j ≫ extensionCorePostcomp (A j) (m j) = g.app (op n) ≫ b' j
  full_naturality : ∀ j,
    f j ≫ extensionCorePostcomp (B j) (m j) = g.app (op (n + 1)) ≫ f' j

namespace SimultaneousPrescribedExtensionTowerStep

variable {F G : ℕᵒᵖ ⥤ SSet.{u}} {g : F ⟶ G} {n : ℕ}
  (d : SimultaneousPrescribedExtensionTowerStep g n)

/-- The comparison of chosen pullbacks associated to the two successor presentations. -/
noncomputable abbrev pullbackMap :
    simultaneousPrescribedExtensions d.i d.b ⟶ simultaneousPrescribedExtensions d.i d.b' :=
  simultaneousPrescribedExtensionMap d.i d.m (g.app (op n)) d.b d.b' d.boundary_naturality

/-- The actual comparison at the successor stage is identified with the canonical
comparison of simultaneous extensions by the chosen pullback isomorphisms. -/
theorem isoPullback_naturality :
    d.pullback_F.isoPullback.hom ≫ d.pullbackMap =
      g.app (op (n + 1)) ≫ d.pullback_G.isoPullback.hom := by
  apply pullback.hom_ext
  · apply Pi.hom_ext _ _
    intro j
    simpa only [pullbackMap, Category.assoc, simultaneousPrescribedExtensionMap_fst_π,
      IsPullback.isoPullback_hom_fst_assoc, Pi.lift_comp_π, Pi.lift_comp_π_assoc] using
      d.full_naturality j
  · simpa only [pullbackMap, Category.assoc, simultaneousPrescribedExtensionMap_snd,
      IsPullback.isoPullback_hom_snd, IsPullback.isoPullback_hom_snd_assoc] using
      g.naturality ((homOfLE (Nat.le_add_right n 1)).op)

include d

/-- The source transition is a Kan fibration by base change of the product restriction. -/
theorem fibration_F : Fibration (F.map (homOfLE (Nat.le_add_right n 1)).op) := by
  have h := fibration_simultaneousExtensionCoreRestriction d.i d.Q d.mono_i d.quasicategory_Q
  exact (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback d.pullback_F
      ((modelCategoryQuillen.fibration_iff _).1 h))

/-- The target transition is a Kan fibration by base change of the product restriction. -/
theorem fibration_G : Fibration (G.map (homOfLE (Nat.le_add_right n 1)).op) := by
  have h := fibration_simultaneousExtensionCoreRestriction d.i d.Q' d.mono_i d.quasicategory_Q'
  exact (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback d.pullback_G
      ((modelCategoryQuillen.fibration_iff _).1 h))

/-- A simplicial homotopy equivalence between the preceding Kan stages induces one
between the actual successor stages. -/
theorem hasSimplicialHomotopyInverse_app [(F.obj (op n)).KanComplex] [(G.obj (op n)).KanComplex]
    (hg : HasSimplicialHomotopyInverse (g.app (op n))) :
    HasSimplicialHomotopyInverse (g.app (op (n + 1))) := by
  have hmap : HasSimplicialHomotopyInverse d.pullbackMap :=
    hasSimplicialHomotopyInverse_simultaneousPrescribedExtensionMap d.i d.m (g.app (op n))
      d.b d.b' d.boundary_naturality d.mono_i d.quasicategory_Q d.quasicategory_Q' d.hm hg
  let : Fibration (F.map (homOfLE (Nat.le_add_right n 1)).op) := d.fibration_F
  let : Fibration (G.map (homOfLE (Nat.le_add_right n 1)).op) := d.fibration_G
  let : (F.obj (op (n + 1))).KanComplex :=
    isFibrant_of_fibration (F.map (homOfLE (Nat.le_add_right n 1)).op)
  let : (G.obj (op (n + 1))).KanComplex :=
    isFibrant_of_fibration (G.map (homOfLE (Nat.le_add_right n 1)).op)
  let e := d.pullback_F.isoPullback
  let e' := d.pullback_G.isoPullback
  let : (simultaneousPrescribedExtensions d.i d.b).KanComplex := isFibrant_of_fibration e.inv
  let : (simultaneousPrescribedExtensions d.i d.b').KanComplex := isFibrant_of_fibration e'.inv
  refine hasSimplicialHomotopyInverse_of_iso_square d.pullbackMap _ e.inv e'.inv ?_ hmap
  simpa [e, e', Category.assoc] using
    congrArg (fun k => e.inv ≫ k ≫ e'.inv) d.isoPullback_naturality

end SimultaneousPrescribedExtensionTowerStep

/-- An initial simplicial homotopy equivalence of Kan stages induces one on the
limits of the two towers of simultaneous prescribed extensions. -/
theorem hasSimplicialHomotopyInverse_limMap_of_simultaneousPrescribedExtensionTowers
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (g : F ⟶ G) (step : ∀ n, SimultaneousPrescribedExtensionTowerStep g n)
    (hF₀ : (F.obj (op 0)).KanComplex) (hG₀ : (G.obj (op 0)).KanComplex)
    (hg₀ : HasSimplicialHomotopyInverse (g.app (op 0))) :
    HasSimplicialHomotopyInverse (limMap g) :=
  hasSimplicialHomotopyInverse_limMap_of_kanTowerSteps g hF₀ hG₀
    (fun n => (step n).fibration_F) (fun n => (step n).fibration_G) hg₀
    (fun n => (step n).hasSimplicialHomotopyInverse_app)

private theorem fibration_limitProjection_of_kanTower {F : ℕᵒᵖ ⥤ SSet.{u}}
    (h : ∀ n, Fibration (F.map (homOfLE (Nat.le_add_right n 1)).op)) :
    Fibration (limit.π F (op 0)) := by
  apply (modelCategoryQuillen.fibration_iff _).2
  intro X Y i hi
  exact InfinityCosmos.towerProjection_hasLiftingProperty (limit.isLimit F)
    (fun n => (modelCategoryQuillen.fibration_iff _).1 (h n) i hi)

/-- Both projections from the limits to the initial stages are Kan fibrations. -/
theorem fibration_limitProjection_of_simultaneousPrescribedExtensionTowers
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (g : F ⟶ G) (step : ∀ n, SimultaneousPrescribedExtensionTowerStep g n) :
    Fibration (limit.π F (op 0)) ∧ Fibration (limit.π G (op 0)) :=
  ⟨fibration_limitProjection_of_kanTower (fun n => (step n).fibration_F),
    fibration_limitProjection_of_kanTower (fun n => (step n).fibration_G)⟩

section

variable {F G : ℕᵒᵖ ⥤ SSet.{u}} {P P' : SSet.{u}} (g : F ⟶ G) (s : P ⟶ P')
  (a : P ⟶ F.obj (op 0)) (a' : P' ⟶ G.obj (op 0)) (w : a ≫ g.app (op 0) = s ≫ a')

/-- The actual map of pullbacks of the two limit projections along compatible
prescriptions on the initial stages. -/
@[expose]
noncomputable def relativePrescribedExtensionTowerMap :
    pullback (limit.π F (op 0)) a ⟶ pullback (limit.π G (op 0)) a' :=
  pullback.map (limit.π F (op 0)) a (limit.π G (op 0)) a' (limMap g) s (g.app (op 0))
    (limMap_π g (op 0)).symm w

/-- The relative comparison applies the limit map to the full extension. -/
@[reassoc (attr := simp)]
theorem relativePrescribedExtensionTowerMap_fst :
    relativePrescribedExtensionTowerMap g s a a' w ≫ pullback.fst (limit.π G (op 0)) a' =
      pullback.fst (limit.π F (op 0)) a ≫ limMap g := by
  simp [relativePrescribedExtensionTowerMap, pullback.map]

/-- The relative comparison applies `s` to the parameter. -/
@[reassoc (attr := simp)]
theorem relativePrescribedExtensionTowerMap_snd :
    relativePrescribedExtensionTowerMap g s a a' w ≫ pullback.snd (limit.π G (op 0)) a' =
      pullback.snd (limit.π F (op 0)) a ≫ s := by
  simp [relativePrescribedExtensionTowerMap, pullback.map]

end

/-- Over compatible Kan parameters, a simplicial homotopy equivalence of parameters
induces one on the relative pullbacks of the tower limits. -/
theorem hasSimplicialHomotopyInverse_relativePrescribedExtensionTowerMap
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (g : F ⟶ G) (step : ∀ n, SimultaneousPrescribedExtensionTowerStep g n)
    (hF₀ : (F.obj (op 0)).KanComplex) (hG₀ : (G.obj (op 0)).KanComplex)
    (hg₀ : HasSimplicialHomotopyInverse (g.app (op 0)))
    {P P' : SSet.{u}} [P.KanComplex] [P'.KanComplex] (s : P ⟶ P')
    (a : P ⟶ F.obj (op 0)) (a' : P' ⟶ G.obj (op 0))
    (w : a ≫ g.app (op 0) = s ≫ a') (hs : HasSimplicialHomotopyInverse s) :
    HasSimplicialHomotopyInverse (relativePrescribedExtensionTowerMap g s a a' w) := by
  obtain ⟨hF, hG⟩ := fibration_limitProjection_of_simultaneousPrescribedExtensionTowers g step
  have hg := hasSimplicialHomotopyInverse_limMap_of_simultaneousPrescribedExtensionTowers
    g step hF₀ hG₀ hg₀
  let : (F.obj (op 0)).KanComplex := hF₀
  let : (G.obj (op 0)).KanComplex := hG₀
  let : Fibration (limit.π F (op 0)) := hF
  let : Fibration (limit.π G (op 0)) := hG
  let : (limit F).KanComplex := isFibrant_of_fibration (limit.π F (op 0))
  let : (limit G).KanComplex := isFibrant_of_fibration (limit.π G (op 0))
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans s (limMap g) (g.app (op 0))
    w.symm (limMap_π g (op 0)) hs hg hg₀

/-- The induced map from the fiber over a point to the fiber over its image
has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_relativePrescribedExtensionTowerMap_point
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (g : F ⟶ G) (step : ∀ n, SimultaneousPrescribedExtensionTowerStep g n)
    (hF₀ : (F.obj (op 0)).KanComplex) (hG₀ : (G.obj (op 0)).KanComplex)
    (hg₀ : HasSimplicialHomotopyInverse (g.app (op 0))) (a : (Δ[0] : SSet.{u}) ⟶ F.obj (op 0)) :
    HasSimplicialHomotopyInverse
      (relativePrescribedExtensionTowerMap g (𝟙 _) a (a ≫ g.app (op 0)) (by simp)) := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  apply hasSimplicialHomotopyInverse_relativePrescribedExtensionTowerMap g step hF₀ hG₀ hg₀
  refine ⟨𝟙 _, ?_, ?_⟩ <;> rw [Category.id_comp] <;>
    exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩

end LeanFormalizations.Quasicategories
