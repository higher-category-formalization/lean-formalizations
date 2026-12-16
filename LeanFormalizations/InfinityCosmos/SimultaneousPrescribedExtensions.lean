module

public import LeanFormalizations.InfinityCosmos.PrescribedExtensionComparison

import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Simultaneous prescribed extensions

For a small family of free attachments with a common parameter, form the
product of the core restriction maps and pull it back along the family of
prescriptions. This realizes the product and homotopy pullback step of
[Directed Type Theory, Phase II 3a I, §4][dtt-cosmos]. The shape of the
restriction comes from Riehl–Verity, [*Elements of ∞-Category Theory*,
Proposition 6.2.8(i)–(ii), display (6.2.9)][elements].

The product restriction is a Kan fibration. A categorical equivalence at
each target and a simplicial homotopy equivalence of the Kan parameters
induce a simplicial homotopy equivalence on the actual pullbacks.

Mathlib APIs used under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Product projections and lifts][product] and [product maps][product-map] by
  Kim Morrison and Bhavik Mehta, copyright (c) 2018 Kim Morrison.
* [Products of right lifting maps][rlp] by Jack McKoen and Joël Riou,
  copyright (c) 2024 Jack McKoen, and [stability under limits][limits] by
  Andrew Yang and Joël Riou, copyright (c) 2022 Andrew Yang.
* [Terminal objects][terminal] by Kim Morrison and Bhavik Mehta,
  copyright (c) 2019 Kim Morrison.
* [Fibrant objects][fibrant], [relative homotopies][relative], and
  [simplicial homotopies][homotopy] by Joël Riou, copyright (c) 2025 Joël Riou
  for the first two and copyright (c) 2026 Joël Riou for the third.
* [Simplicial cylinder endpoints][endpoints] by Joël Riou and Jack McKoen,
  copyright (c) 2024 Joël Riou.
* [Pullback maps][pullback] by Kim Morrison, Markus Himmel, Bhavik Mehta,
  Andrew Yang, Emily Riehl and Calle Sönne, copyright (c) 2018 Kim Morrison.

[dtt-cosmos]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
[elements]: https://math.jhu.edu/~eriehl/elements.pdf#page=204
[product]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L156-L200
[product-map]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L257-L279
[rlp]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L95-L100
[limits]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L487-L490
[terminal]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L78-L86
[fibrant]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/ModelCategory/IsCofibrant.lean#L80-L92
[relative]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/RelativeMorphism.lean#L83-L92
[homotopy]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Homotopy.lean#L47-L63
[endpoints]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L174-L207
[pullback]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L266-L270
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section

variable {J : Type u} {A B Q Q' : J → SSet.{u}} {T T' : SSet.{u}}

private theorem fibration_piMap {X Y : J → SSet.{u}} (f : ∀ j, X j ⟶ Y j)
    (hf : ∀ j, Fibration (f j)) : Fibration (Limits.Pi.map f) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  apply SSet.modelCategoryQuillen.J.rlp.limMap
  intro j
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 (hf j.as)

/-- A small product of Kan complexes is a Kan complex. -/
theorem kanComplex_pi (X : J → SSet.{u}) (hX : ∀ j, (X j).KanComplex) :
    (∏ᶜ X).KanComplex := by
  let Y : J → SSet.{u} := fun _ => ⊤_ SSet.{u}
  have hY : IsTerminal (∏ᶜ Y) :=
    IsTerminal.ofUniqueHom (fun Z => Pi.lift (fun _ => terminal.from Z))
      (fun Z f => Pi.hom_ext _ _ (fun j => by
        rw [Pi.lift_comp_π]
        exact terminalIsTerminal.hom_ext _ _))
  exact (isFibrant_iff_of_isTerminal (Limits.Pi.map (fun j => terminal.from (X j))) hY).2
    (fibration_piMap _ hX)

private def homotopy_piMap {X Y : J → SSet.{u}} {f g : ∀ j, X j ⟶ Y j}
    (H : ∀ j, SSet.Homotopy (f j) (g j)) : SSet.Homotopy (Limits.Pi.map f) (Limits.Pi.map g) where
  h := Pi.lift (fun j => (Pi.π X j ▷ Δ[1]) ≫ (H j).h)
  h₀ := by
    change ι₀ ≫ _ = Limits.Pi.map f
    apply Pi.hom_ext _ _
    intro j
    simp only [Category.assoc, Pi.lift_comp_π, Limits.Pi.map_π, SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]
  h₁ := by
    change ι₁ ≫ _ = Limits.Pi.map g
    apply Pi.hom_ext _ _
    intro j
    simp only [Category.assoc, Pi.lift_comp_π, Limits.Pi.map_π, SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

/-- A small product of maps with simplicial homotopy inverses has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_piMap {X Y : J → SSet.{u}}
    (f : ∀ j, X j ⟶ Y j) (hf : ∀ j, HasSimplicialHomotopyInverse (f j)) :
    HasSimplicialHomotopyInverse (Limits.Pi.map f) := by
  choose g H K using hf
  refine ⟨Limits.Pi.map g, ?_, ?_⟩
  · rw [Limits.Pi.map_comp_map, ← Limits.Pi.map_id (f := X)]
    exact ⟨homotopy_piMap (fun j => (H j).some)⟩
  · rw [Limits.Pi.map_comp_map, ← Limits.Pi.map_id (f := Y)]
    exact ⟨homotopy_piMap (fun j => (K j).some)⟩

/-- Simultaneous restriction on the cores of the function spaces. -/
abbrev simultaneousExtensionCoreRestriction (i : ∀ j, A j ⟶ B j) (Q : J → SSet.{u}) :
    (∏ᶜ fun j => extensionCore (B j) (Q j)) ⟶ (∏ᶜ fun j => extensionCore (A j) (Q j)) :=
  Limits.Pi.map (fun j => extensionCoreRestriction (i j) (Q j))

/-- The product of core restrictions along simplicial monomorphisms is a Kan fibration. -/
theorem fibration_simultaneousExtensionCoreRestriction (i : ∀ j, A j ⟶ B j)
    (Q : J → SSet.{u}) (hi : ∀ j, Mono (i j)) (hQ : ∀ j, (Q j).Quasicategory) :
    Fibration (simultaneousExtensionCoreRestriction i Q) := by
  apply fibration_piMap
  intro j
  let : Mono (i j) := hi j
  let : (Q j).Quasicategory := hQ j
  exact fibration_extensionCoreRestriction (i j) (Q j)

/-- The space of simultaneous extensions over one common parameter. -/
abbrev simultaneousPrescribedExtensions (i : ∀ j, A j ⟶ B j)
    (b : ∀ j, T ⟶ extensionCore (A j) (Q j)) : SSet.{u} :=
  pullback (simultaneousExtensionCoreRestriction i Q) (Pi.lift b)

variable (i : ∀ j, A j ⟶ B j) (m : ∀ j, Q j ⟶ Q' j) (r : T ⟶ T')
  (b : ∀ j, T ⟶ extensionCore (A j) (Q j)) (b' : ∀ j, T' ⟶ extensionCore (A j) (Q' j))
  (w : ∀ j, b j ≫ extensionCorePostcomp (A j) (m j) = r ≫ b' j)

/-- Product restriction commutes with the product of the core postcomposition maps. -/
theorem simultaneousExtensionCoreRestriction_naturality :
    simultaneousExtensionCoreRestriction i Q ≫
        Limits.Pi.map (fun j => extensionCorePostcomp (A j) (m j)) =
      Limits.Pi.map (fun j => extensionCorePostcomp (B j) (m j)) ≫
        simultaneousExtensionCoreRestriction i Q' := by
  apply Pi.hom_ext _ _
  intro j
  simpa only [Category.assoc, simultaneousExtensionCoreRestriction, Limits.Pi.map_π,
    Limits.Pi.map_π_assoc] using
    congrArg (fun f => Pi.π (fun j => extensionCore (B j) (Q j)) j ≫ f)
      (extensionCoreRestriction_naturality (i j) (m j))

include w in
private theorem simultaneousPrescriptions_naturality :
    Pi.lift b ≫ Limits.Pi.map (fun j => extensionCorePostcomp (A j) (m j)) =
      r ≫ Pi.lift b' := by
  apply Pi.hom_ext _ _
  intro j
  simpa only [Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc] using w j

/-- The actual pullback map induced by the parameter comparison and the family of
postcomposition maps. -/
@[expose]
def simultaneousPrescribedExtensionMap :
    simultaneousPrescribedExtensions i b ⟶ simultaneousPrescribedExtensions i b' :=
  pullback.map (simultaneousExtensionCoreRestriction i Q) (Pi.lift b)
    (simultaneousExtensionCoreRestriction i Q') (Pi.lift b')
    (Limits.Pi.map (fun j => extensionCorePostcomp (B j) (m j))) r
    (Limits.Pi.map (fun j => extensionCorePostcomp (A j) (m j)))
    (simultaneousExtensionCoreRestriction_naturality i m)
    (by exact simultaneousPrescriptions_naturality m r b b' w)

/-- The comparison applies `r` to the common parameter. -/
@[reassoc (attr := simp)]
theorem simultaneousPrescribedExtensionMap_snd :
    simultaneousPrescribedExtensionMap i m r b b' w ≫
        pullback.snd (simultaneousExtensionCoreRestriction i Q') (Pi.lift b') =
      pullback.snd (simultaneousExtensionCoreRestriction i Q) (Pi.lift b) ≫ r := by
  simp [simultaneousPrescribedExtensionMap, pullback.map]

/-- The comparison postcomposes the full diagram at `j` by `m j`. -/
@[reassoc (attr := simp)]
theorem simultaneousPrescribedExtensionMap_fst_π (j : J) :
    simultaneousPrescribedExtensionMap i m r b b' w ≫
        pullback.fst (simultaneousExtensionCoreRestriction i Q') (Pi.lift b') ≫
        Pi.π (fun j => extensionCore (B j) (Q' j)) j =
      pullback.fst (simultaneousExtensionCoreRestriction i Q) (Pi.lift b) ≫
        Pi.π (fun j => extensionCore (B j) (Q j)) j ≫ extensionCorePostcomp (B j) (m j) := by
  simp [simultaneousPrescribedExtensionMap, pullback.map]

/-- Pointwise categorical equivalences and an equivalence of the Kan parameters give
a simplicial homotopy inverse to the comparison of simultaneous prescribed extensions. -/
theorem hasSimplicialHomotopyInverse_simultaneousPrescribedExtensionMap
    [T.KanComplex] [T'.KanComplex] (hi : ∀ j, Mono (i j))
    (hQ : ∀ j, (Q j).Quasicategory) (hQ' : ∀ j, (Q' j).Quasicategory)
    (hm : ∀ j, categoricalEquivalences (m j)) (hr : HasSimplicialHomotopyInverse r) :
    HasSimplicialHomotopyInverse (simultaneousPrescribedExtensionMap i m r b b' w) := by
  have coreKan (S R : J → SSet.{u}) (hR : ∀ j, (R j).Quasicategory) :
      (∏ᶜ fun j => extensionCore (S j) (R j)).KanComplex := by
    apply kanComplex_pi
    intro j
    let : (R j).Quasicategory := hR j
    exact kanComplex_equivalenceCore _
  let : (∏ᶜ fun j => extensionCore (A j) (Q j)).KanComplex := coreKan A Q hQ
  let : (∏ᶜ fun j => extensionCore (B j) (Q j)).KanComplex := coreKan B Q hQ
  let : (∏ᶜ fun j => extensionCore (A j) (Q' j)).KanComplex := coreKan A Q' hQ'
  let : (∏ᶜ fun j => extensionCore (B j) (Q' j)).KanComplex := coreKan B Q' hQ'
  let : Fibration (simultaneousExtensionCoreRestriction i Q) :=
    fibration_simultaneousExtensionCoreRestriction i Q hi hQ
  let : Fibration (simultaneousExtensionCoreRestriction i Q') :=
    fibration_simultaneousExtensionCoreRestriction i Q' hi hQ'
  have postcompEquivalence (S : J → SSet.{u}) :
      HasSimplicialHomotopyInverse (Limits.Pi.map (fun j => extensionCorePostcomp (S j) (m j))) := by
    apply hasSimplicialHomotopyInverse_piMap
    intro j
    let : (Q j).Quasicategory := hQ j
    let : (Q' j).Quasicategory := hQ' j
    exact hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
      ((hm j).ihom_map (S j))
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans r
    (Limits.Pi.map (fun j => extensionCorePostcomp (B j) (m j)))
    (Limits.Pi.map (fun j => extensionCorePostcomp (A j) (m j)))
    (simultaneousPrescriptions_naturality m r b b' w).symm
    (simultaneousExtensionCoreRestriction_naturality i m).symm hr
    (postcompEquivalence B) (postcompEquivalence A)

end

end LeanFormalizations.Quasicategories
