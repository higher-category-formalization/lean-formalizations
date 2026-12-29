module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
public import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison
public import LeanFormalizations.Quasicategories.EdgeTransport
import all LeanFormalizations.Quasicategories.CoherentMappingSpaceTransport
import all LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Naturality of transport on strict cylinder fibers

Use coherent representatives as in [Elements 1.4.3(ii)](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=47).
The simultaneous change of both endpoints is natural up to a coherent homotopy
for the image paths. Compare the two lifts over the same source evaluation,
then evaluate their homotopy at the target. No functorial splitting is needed.

For [adjunctions](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=54), if the endpoint maps
already land in the joint space, any given pair of raw homotopies restricts
uniquely. This does not assert existence of compatible joint endpoint maps.

Reuses the [evaluation squares](https://github.com/higher-category-formalization/lean-formalizations/blob/94f30183f25de6be662cb5df57ca37b8d4095e5f/LeanFormalizations/Quasicategories/CoherentMappingSpaceTransport.lean#L49-L108)
and the [coherent cylinder lifting argument](https://github.com/higher-category-formalization/lean-formalizations/blob/94f30183f25de6be662cb5df57ca37b8d4095e5f/LeanFormalizations/Quasicategories/TrivialFibrationIsoClasses.lean#L124-L167).
Mathlib's [walking isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L141-L164)
by Johns Hopkins Category Theory Seminar and Arnoud van der Leer
(copyright (c) 2026 Johns Hopkins Category Theory Seminar), and
[connected components](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/PiZero.lean)
by Joël Riou (copyright (c) 2026 Joël Riou) are licensed under Apache-2.0.
All rights reserved. See `LICENSES/Mathlib-Apache-2.0.txt`.
Original contributions are licensed under MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.Quasicategories.MappingTransport

noncomputable section

section Evaluation

variable {E E' B B' : SSet.{v}}

/-- Point evaluation with the fiber indexed by its specified base map. -/
def evaluate {p : E ⟶ B} (g : coherentIso.{v} ⟶ B)
    (i : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v}) {b : (Δ[0] : SSet.{v}) ⟶ B}
    (h : i ≫ g = b) : sectionSpace p g ⟶ pullback p b :=
  pointSectionEvaluation p g i ≫ eqToHom (congrArg (fun a ↦ pullback p a) h)

private theorem evaluation_square
    {a : E ⟶ E'} {p : E ⟶ B} {q : E' ⟶ B'} {d : B ⟶ B'}
    (sq : CommSq a p q d) (g : coherentIso.{v} ⟶ B)
    (i : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v})
    {b : (Δ[0] : SSet.{v}) ⟶ B} {c : (Δ[0] : SSet.{v}) ⟶ B'}
    (h : i ≫ g = b) (k : i ≫ (g ≫ d) = c) :
    sectionMap sq g ≫ evaluate (g ≫ d) i k =
      evaluate g i h ≫ fiberMap sq (v := b) (w := c) (by rw [← h, Category.assoc, k]) := by
  subst b c
  simpa only [evaluate, eqToHom_refl, Category.comp_id] using
    sectionMap_pointSectionEvaluation sq g i

theorem evaluation_rlp {p : E ⟶ B} (hp : categoricalFibrations p) (g : coherentIso.{v} ⟶ B)
    (i : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v})
    (e : Arrow.mk coherentIso.sourceInclusion.{v} ≅ Arrow.mk i)
    {b : (Δ[0] : SSet.{v}) ⟶ B} (h : i ≫ g = b) :
    (monomorphisms SSet.{v}).rlp (evaluate (p := p) g i h) :=
  (monomorphisms SSet.{v}).rlp.comp_mem _ _
    (rlp_monomorphisms_pointSectionEvaluation_coherent hp g i e)
    ((monomorphisms SSet.{v}).rlp.of_isIso _)

end Evaluation


variable {X Y : SSet.{v}} (α β : coherentIso.{v} ⟶ X)

/-- Restrict a family of arrows over two coherent paths at a marked vertex.
Both endpoints of every arrow in the fiber are fixed strictly. -/
def atVertex (z : coherentIso.{v} _⦋0⦌) :
    sectionSpace (arrowEndpoints X) (lift α β) ⟶
      cylinderMappingFiber (α.app (op ⦋0⦌) z) (β.app (op ⦋0⦌) z) :=
  evaluate (p := arrowEndpoints X) (lift α β) (SSet.const z)
    (SSet.const_comp (X := Δ[0]) z (lift α β))

private theorem evaluations (f : X ⟶ Y) :
    ∃ m : sectionSpace (arrowEndpoints X) (lift α β) ⟶
        sectionSpace (arrowEndpoints Y) (lift (α ≫ f) (β ≫ f)),
      ∀ z : coherentIso.{v} _⦋0⦌, m ≫ atVertex (α ≫ f) (β ≫ f) z =
        atVertex α β z ≫ cylinderMappingFiberMap f (α.app _ z) (β.app _ z) := by
  refine ⟨sectionMap (arrowEndpointsSquare f) (lift α β), fun z ↦ ?_⟩
  have h := evaluation_square (arrowEndpointsSquare f) (lift α β) (SSet.const z)
    (SSet.const_comp (X := Δ[0]) z (lift α β))
    (SSet.const_comp (X := Δ[0]) z (lift α β ≫ (f ⊗ₘ f)))
  rw [← fiberMap_arrowEndpoints]
  exact h

private theorem atVertex_rlp [X.Quasicategory] (z : coherentIso.{v} _⦋0⦌)
    (e : Arrow.mk coherentIso.sourceInclusion.{v} ≅
      Arrow.mk (SSet.const z : Δ[0] ⟶ coherentIso.{v})) :
    (monomorphisms SSet.{v}).rlp (atVertex α β z) := by
  let : (X ⊗ X).Quasicategory := quasicategory_tensorSquare X
  exact evaluation_rlp (categoricalFibrations_of_quasicategoryIsofibrations
    (quasicategoryIsofibrations_arrowEndpoints X)) (lift α β) _ e _

theorem start_rlp [X.Quasicategory] :
    (monomorphisms SSet.{v}).rlp (atVertex α β coherentIso.x₀) :=
  atVertex_rlp α β coherentIso.x₀ (eqToIso (congrArg Arrow.mk coherentIso.sourceInclusion_eq_const))

theorem finish_rlp [X.Quasicategory] :
    (monomorphisms SSet.{v}).rlp (atVertex α β coherentIso.x₁) :=
  atVertex_rlp α β coherentIso.x₁ (Arrow.isoMk (Iso.refl _) coherentEndpointSwap (by
    rw [Iso.refl_hom, Category.id_comp]
    exact sourceInclusion_comp_coherentEndpointSwap.symm))


private theorem cancelEndpoint {A B S : SSet.{v}} {p : S ⟶ A} {q : S ⟶ B}
    {s : A ⟶ S} {t : B ⟶ S} (hq : (monomorphisms SSet.{v}).rlp q)
    (hs : s ≫ p = 𝟙 A) (ht : t ≫ q = 𝟙 B) :
    Nonempty (SSet.Homotopy ((s ≫ q) ≫ t ≫ p) (𝟙 A)) := by
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hq
    (show ((s ≫ q) ≫ t) ≫ q = s ≫ q by rw [Category.assoc, ht, Category.comp_id])
    (rfl : s ≫ q = s ≫ q)
  exact ⟨homotopyOfCoherentCylinder (H ≫ p)
    (by rw [← Category.assoc, h₀, Category.assoc])
    (by rw [← Category.assoc, h₁, hs])⟩

local notation "A" => cylinderMappingFiber (CategoryTheory.NatTrans.app α (op ⦋0⦌) coherentIso.x₀)
  (CategoryTheory.NatTrans.app β (op ⦋0⦌) coherentIso.x₀)
local notation "B" => cylinderMappingFiber (CategoryTheory.NatTrans.app α (op ⦋0⦌) coherentIso.x₁)
  (CategoryTheory.NatTrans.app β (op ⦋0⦌) coherentIso.x₁)

theorem section_exists [X.Quasicategory] :
    ∃ s : A ⟶ sectionSpace (arrowEndpoints X) (lift α β),
      s ≫ atVertex α β coherentIso.x₀ = 𝟙 A :=
  SSet.exists_section_of_rlp_mono (start_rlp α β)

/-- Every splitting at the first endpoint gives an equivalence.
The inverse may use any splitting at the second endpoint. -/
theorem transport [X.Quasicategory]
    {s : A ⟶ sectionSpace (arrowEndpoints X) (lift α β)}
    (hs : s ≫ atVertex α β coherentIso.x₀ = 𝟙 A) :
    HasSimplicialHomotopyInverse (s ≫ atVertex α β coherentIso.x₁) := by
  obtain ⟨t, ht⟩ := SSet.exists_section_of_rlp_mono (finish_rlp α β)
  exact ⟨t ≫ atVertex α β coherentIso.x₀, cancelEndpoint (finish_rlp α β) hs ht,
    cancelEndpoint (start_rlp α β) ht hs⟩


variable (f : X ⟶ Y)

local notation "A'" => cylinderMappingFiber (NatTrans.app (α ≫ f) (op ⦋0⦌) coherentIso.x₀)
  (NatTrans.app (β ≫ f) (op ⦋0⦌) coherentIso.x₀)
local notation "B'" => cylinderMappingFiber (NatTrans.app (α ≫ f) (op ⦋0⦌) coherentIso.x₁)
  (NatTrans.app (β ≫ f) (op ⦋0⦌) coherentIso.x₁)
local notation "m₀" => cylinderMappingFiberMap f (NatTrans.app α (op ⦋0⦌) coherentIso.x₀)
  (NatTrans.app β (op ⦋0⦌) coherentIso.x₀)
local notation "m₁" => cylinderMappingFiberMap f (NatTrans.app α (op ⦋0⦌) coherentIso.x₁)
  (NatTrans.app β (op ⦋0⦌) coherentIso.x₁)

/-- Naturality for any two choices of lifts, with the target paths given
by postcomposition. Only the receiving quasicategory needs horn fillers. -/
theorem naturality [Y.Quasicategory]
    {s : A ⟶ sectionSpace (arrowEndpoints X) (lift α β)}
    {t : A' ⟶ sectionSpace (arrowEndpoints Y) (lift (α ≫ f) (β ≫ f))}
    (hs : s ≫ atVertex α β coherentIso.x₀ = 𝟙 A)
    (ht : t ≫ atVertex (α ≫ f) (β ≫ f) coherentIso.x₀ = 𝟙 A') :
    ∃ H : A ⊗ coherentIso.{v} ⟶ B',
      lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H =
        (s ≫ atVertex α β coherentIso.x₁) ≫ m₁ ∧
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H =
        m₀ ≫ t ≫ atVertex (α ≫ f) (β ≫ f) coherentIso.x₁ := by
  obtain ⟨m, hm⟩ := evaluations α β f
  let p := atVertex (α ≫ f) (β ≫ f) coherentIso.x₀
  have a : (s ≫ m) ≫ p = m₀ := by
    rw [Category.assoc, hm coherentIso.x₀, ← Category.assoc, hs, Category.id_comp]
  have b : (m₀ ≫ t) ≫ p = m₀ := by erw [Category.assoc, ht, Category.comp_id]
  obtain ⟨H, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms
    (start_rlp (α ≫ f) (β ≫ f)) a b
  refine ⟨H ≫ atVertex (α ≫ f) (β ≫ f) coherentIso.x₁, ?_, ?_⟩
  · rw [← Category.assoc, h₀, Category.assoc, hm, Category.assoc]
  · rw [← Category.assoc, h₁, Category.assoc]

/-- Fix the source transport before choosing the comparison functor.
Each comparison admits a compatible transport in its target. -/
theorem naturalTransport [X.Quasicategory] :
    ∃ a : A ⟶ B, HasSimplicialHomotopyInverse a ∧
      ∀ {Y : SSet.{v}} [Y.Quasicategory] (f : X ⟶ Y),
        ∃ b : cylinderMappingFiber ((α ≫ f).app _ coherentIso.x₀)
            ((β ≫ f).app _ coherentIso.x₀) ⟶
            cylinderMappingFiber ((α ≫ f).app _ coherentIso.x₁)
              ((β ≫ f).app _ coherentIso.x₁),
          HasSimplicialHomotopyInverse b ∧
          ∃ H : A ⊗ coherentIso.{v} ⟶
              cylinderMappingFiber ((α ≫ f).app _ coherentIso.x₁) ((β ≫ f).app _ coherentIso.x₁),
            lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H =
              a ≫ cylinderMappingFiberMap f (α.app _ coherentIso.x₁) (β.app _ coherentIso.x₁) ∧
            lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H =
              cylinderMappingFiberMap f (α.app _ coherentIso.x₀) (β.app _ coherentIso.x₀) ≫ b := by
  obtain ⟨s, hs⟩ := section_exists α β
  refine ⟨_, transport α β hs, ?_⟩
  intro Y _ f
  obtain ⟨t, ht⟩ := section_exists (α ≫ f) (β ≫ f)
  exact ⟨_, transport _ _ ht, naturality α β f hs ht⟩


/-- A coherent homotopy with factored endpoints stays in the chosen
components. The lift is unique as a map of simplicial sets. -/
theorem restrictHomotopy {S T : SSet.{v}} (P : π₀ T → Prop)
    {u v' : S ⟶ (componentSubcomplex P : SSet.{v})}
    (H : S ⊗ coherentIso.{v} ⟶ T)
    (h₀ : lift (𝟙 S) (SSet.const coherentIso.x₀) ≫ H = u ≫ (componentSubcomplex P).ι)
    (h₁ : lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ H = v' ≫ (componentSubcomplex P).ι) :
    ∃! K : S ⊗ coherentIso.{v} ⟶ (componentSubcomplex P : SSet.{v}),
      K ≫ (componentSubcomplex P).ι = H ∧
      lift (𝟙 S) (SSet.const coherentIso.x₀) ≫ K = u ∧
      lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ K = v' := by
  have h : ∀ z : (S ⊗ coherentIso.{v}) _⦋0⦌, P (π₀.mk (H.app _ z)) := by
    rintro ⟨s, z⟩
    let a : coherentIso.{v}.Edge coherentIso.x₀ z :=
      Edge.mk (ComposableArrows.mk₁ (Codiscrete.iso WalkingIso.zero (z.obj 0)).hom)
        (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
    let b : (S ⊗ coherentIso.{v}).Edge (s, coherentIso.x₀) (s, z) :=
      Edge.mk ((Edge.id s).edge, a.edge)
        (Prod.ext (Edge.id s).src_eq a.src_eq) (Prod.ext (Edge.id s).tgt_eq a.tgt_eq)
    have e : H.app (op ⦋0⦌) (s, coherentIso.x₀) = (u.app (op ⦋0⦌) s).val :=
      congrArg (fun k ↦ k.app (op ⦋0⦌) s) h₀
    rw [← π₀.sound (b.map H), e]
    exact (mem_componentSubcomplex_obj_zero P _).mp (u.app _ s).property
  obtain ⟨K, hK⟩ := (factors_componentSubcomplex_iff P H).mpr h
  refine ⟨K, ⟨hK, ?_, ?_⟩, fun l hl ↦ (cancel_mono (componentSubcomplex P).ι).mp
    (hl.1.trans hK.symm)⟩
  · apply (cancel_mono (componentSubcomplex P).ι).mp
    rw [Category.assoc, hK, h₀]
  · apply (cancel_mono (componentSubcomplex P).ι).mp
    rw [Category.assoc, hK, h₁]


open CartesianMonoidalCategory (lift_fst lift_snd)
open InfinityCosmos HomotopyTwoCategory SimplicialCategory

private theorem pair {M N : SSet.{v}} (P : π₀ M → Prop) (Q : π₀ N → Prop)
    (R : π₀ ((componentSubcomplex P : SSet.{v}) ⊗ (componentSubcomplex Q : SSet.{v})) → Prop)
    {S : SSet.{v}} (a b : S ⟶ (componentSubcomplex R : SSet.{v}))
    (H : S ⊗ coherentIso.{v} ⟶ M)
    (K : S ⊗ coherentIso.{v} ⟶ N)
    (h₀ : lift (𝟙 S) (SSet.const coherentIso.x₀) ≫ H =
      (a ≫ (componentSubcomplex R).ι ≫ fst _ _) ≫ (componentSubcomplex P).ι)
    (h₁ : lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ H =
      (b ≫ (componentSubcomplex R).ι ≫ fst _ _) ≫ (componentSubcomplex P).ι)
    (k₀ : lift (𝟙 S) (SSet.const coherentIso.x₀) ≫ K =
      (a ≫ (componentSubcomplex R).ι ≫ snd _ _) ≫ (componentSubcomplex Q).ι)
    (k₁ : lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ K =
      (b ≫ (componentSubcomplex R).ι ≫ snd _ _) ≫ (componentSubcomplex Q).ι) :
    ∃! W : S ⊗ coherentIso.{v} ⟶ (componentSubcomplex R : SSet.{v}),
      lift (𝟙 S) (SSet.const coherentIso.x₀) ≫ W = a ∧
      lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ W = b ∧
      (W ≫ (componentSubcomplex R).ι ≫ fst _ _) ≫ (componentSubcomplex P).ι = H ∧
      (W ≫ (componentSubcomplex R).ι ≫ snd _ _) ≫ (componentSubcomplex Q).ι = K := by
  obtain ⟨h, ⟨eh, ah, bh⟩, _⟩ := restrictHomotopy P H h₀ h₁
  obtain ⟨k, ⟨ek, ak, bk⟩, _⟩ := restrictHomotopy Q K k₀ k₁
  have aux (z : coherentIso.{v} _⦋0⦌) (c : S ⟶ (componentSubcomplex R : SSet.{v}))
      (u : lift (𝟙 S) (SSet.const z) ≫ h = c ≫ (componentSubcomplex R).ι ≫ fst _ _)
      (v : lift (𝟙 S) (SSet.const z) ≫ k = c ≫ (componentSubcomplex R).ι ≫ snd _ _) :
      lift (𝟙 S) (SSet.const z) ≫ lift h k = c ≫ (componentSubcomplex R).ι := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, u, Category.assoc]
    · rw [Category.assoc, lift_snd, v, Category.assoc]
  obtain ⟨w, ⟨ew, aw, bw⟩, _⟩ := restrictHomotopy R (lift h k)
    (aux _ a ah ak) (aux _ b bh bk)
  refine ⟨w, ⟨aw, bw, ?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, ew, lift_fst]
    exact eh
  · rw [← Category.assoc, ew, lift_snd]
    exact ek
  · rintro t ⟨_, _, th, tk⟩
    apply (cancel_mono (componentSubcomplex R).ι).mp
    rw [ew]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      exact (cancel_mono (componentSubcomplex P).ι).mp (th.trans eh.symm)
    · rw [Category.assoc, lift_snd]
      exact (cancel_mono (componentSubcomplex Q).ι).mp (tk.trans ek.symm)

section Joint

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {L R : C} (l : of L ⟶ of R) (r : of R ⟶ of L)
    [Quasicategory (sHom L L)] [Quasicategory (sHom R R)]

local notation "U" => eligibleUnitRepresentatives l r
local notation "V" => eligibleCounitRepresentatives l r
local notation "J" => jointAdjunctionRepresentatives l r

/-- A pair of coherent homotopies in the raw unit and counit fibers
with common jointly eligible endpoints lifts uniquely through all three
component restrictions. The parameter simplicial set is arbitrary. -/
theorem jointHomotopy {S : SSet.{v}} (a b : S ⟶ (J : SSet.{v}))
    (H : S ⊗ coherentIso.{v} ⟶ unitMappingFiber l r)
    (K : S ⊗ coherentIso.{v} ⟶ counitMappingFiber l r)
    (h₀ : lift (𝟙 S) (SSet.const coherentIso.x₀) ≫ H = (a ≫ (J).ι ≫ fst _ _) ≫ (U).ι)
    (h₁ : lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ H = (b ≫ (J).ι ≫ fst _ _) ≫ (U).ι)
    (k₀ : lift (𝟙 S) (SSet.const coherentIso.x₀) ≫ K = (a ≫ (J).ι ≫ snd _ _) ≫ (V).ι)
    (k₁ : lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ K = (b ≫ (J).ι ≫ snd _ _) ≫ (V).ι) :
    ∃! W : S ⊗ coherentIso.{v} ⟶ (J : SSet.{v}),
      lift (𝟙 S) (SSet.const coherentIso.x₀) ≫ W = a ∧
      lift (𝟙 S) (SSet.const coherentIso.x₁) ≫ W = b ∧
      (W ≫ (J).ι ≫ fst _ _) ≫ (U).ι = H ∧
      (W ≫ (J).ι ≫ snd _ _) ≫ (V).ι = K :=
  pair (fun c ↦ ∃ a : Bicategory.Adjunction l r, a.unit = unitMappingComponentsEquiv l r c)
    (fun c ↦ ∃ a : Bicategory.Adjunction l r, a.counit = counitMappingComponentsEquiv l r c)
    (jointAdjunctionComponent l r) a b H K h₀ h₁ k₀ k₁

end Joint

end

end LeanFormalizations.Quasicategories.MappingTransport
