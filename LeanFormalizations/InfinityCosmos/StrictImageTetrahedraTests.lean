module

import LeanFormalizations.InfinityCosmos.StrictImageTetrahedra
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check relative lifts on both diagrams, a projection with a walking
isomorphism factor, and a strict fiber of a genuine image adjunction.
The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory Limits MonoidalCategory SimplicialCategory SSet MorphismProperty
open scoped Simplicial

universe v u u'

namespace LeanFormalizations.StrictImageTetrahedraTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories JointTetrahedron

noncomputable section

section
variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  {D : Type u'} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F
local notation "α'" => imageRight f g η ε α F
local notation "β'" => imageLeft f g η ε β F

variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom (F.obj Y) (F.obj Y))]

local notation "N" => imageTetrahedraMap f g η ε α β F

local notation "Z" => tetrahedra f g η ε α β
local notation "W" => tetrahedra Ff Fg η' ε' α' β'
local notation "D₁" => tetrahedraEquiv f g η ε α β
local notation "D₂" => tetrahedraEquiv Ff Fg η' ε' α' β'

theorem relative (h : (monomorphisms SSet).rlp (F.map Y Y))
    {K L : SSet.{v}} (j : K ⟶ L) [Mono j] (a : K ⟶ Z) (w : L ⟶ W)
    (hw : a ≫ N = j ≫ w) :
    ∃ z : L ⟶ Z, j ≫ z = a ∧ z ≫ N = w ∧
      Δ[3] ◁ j ≫ (D₁ L z).val.1 = (D₁ K a).val.1 ∧
      Δ[3] ◁ j ≫ (D₁ L z).val.2 = (D₁ K a).val.2 ∧
      (D₁ L z).val.1 ≫ F.map Y Y = (D₂ L w).val.1 ∧
      (D₁ L z).val.2 ≫ F.map Y Y = (D₂ L w).val.2 := by
  have := rlp_imageTetrahedraMap f g η ε α β F h j inferInstance
  have sq : CommSq a j N w := ⟨hw⟩
  have p := tetrahedraEquiv_pre f g η ε α β sq.lift j
  have q := imageTetrahedraMap_diagrams f g η ε α β F sq.lift
  rw [sq.fac_left] at p
  rw [sq.fac_right] at q
  exact ⟨_, sq.fac_left, sq.fac_right, congrArg Prod.fst p.symm, congrArg Prod.snd p.symm,
    congrArg Prod.fst q.symm, congrArg Prod.snd q.symm⟩

end

theorem projection {Q : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ coherentIso ⨯ Q}
    (s t : Side b) {K L : SSet.{v}} (j : K ⟶ L) [Mono j]
    (a : diagrams s t K) (w : diagrams (s.post prod.snd) (t.post prod.snd) L)
    (e₁ : a.val.1 ≫ prod.snd = Δ[3] ◁ j ≫ w.val.1)
    (e₂ : a.val.2 ≫ prod.snd = Δ[3] ◁ j ≫ w.val.2) :
    ∃ z : diagrams s t L, Δ[3] ◁ j ≫ z.val.1 = a.val.1 ∧ Δ[3] ◁ j ≫ z.val.2 = a.val.2 ∧
      z.val.1 ≫ prod.snd = w.val.1 ∧ z.val.2 ≫ prod.snd = w.val.2 :=
  extend_diagrams s t ((monomorphisms SSet).rlp.of_isPullback
    (IsPullback.of_hasBinaryProduct' _ _) coherentIso.rlp_terminal_from) j a w e₁ e₂

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
private abbrev E := EnrichedFunctor.id SSet.{0} QCat.{0}

local instance (X Y : QCat.{0}) : (sHom X Y).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory X Y

theorem walkingArrow :
    ∃ (a : RightFiller i i (Identity.unit A) (Identity.counit A))
      (b : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (z : Δ[0] ⟶ tetrahedra i i (Identity.unit A) (Identity.counit A) a b),
      let k := imageTetrahedraMap i i _ _ a b E
      (monomorphisms SSet).rlp (pullback.snd k (z ≫ k)) := by
  obtain ⟨a, b, _, _, ⟨x⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  have h : (monomorphisms SSet).rlp (E.map A A) := by
    rw [E, EnrichedFunctor.id_map]
    intro X Y j _
    constructor
    intro a b sq
    exact ⟨⟨b, (sq.w.symm.trans (Category.comp_id _)), Category.comp_id _⟩⟩
  exact ⟨a, b, SSet.const x, rlp_prescribedImage i i _ _ a b E h _⟩

end

end LeanFormalizations.StrictImageTetrahedraTests
