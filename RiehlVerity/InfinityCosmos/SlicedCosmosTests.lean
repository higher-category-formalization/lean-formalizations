module

import RiehlVerity.InfinityCosmos.SlicedCosmos
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

open CategoryTheory Enriched Limits SimplicialCategory Opposite

universe v u

namespace LeanFormalizations.SlicedCosmosTests

open InfinityCosmos Quasicategories CompleteSegalSpaces

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (B : C) (p : K.Slice B)

-- Relative powers really are the chosen cotensors, including their evaluation.
theorem power (I : SSet.{v}) :
    let c := (Slice.sliced K B).cotensor I p
    ∃ j : c.obj.left ⟶ (K.cotensor I p.left).obj,
      IsPullback j c.obj.projection
        ((K.cotensor I p.left).postcompose (K.cotensor I B) p.projection)
        (K.cotensor I B).diagonal ∧
      c.eval ≫ (Slice.forget K B).map c.obj p =
        (K.cotensor I p.left).eval ≫ eHomWhiskerRight SSet.{v} j p.left :=
  ⟨_, Slice.powerSquare I p, Slice.evaluation_forget I p⟩

-- Product formation works at the empty index as well.
theorem empty : ∃ c : Fan (fun _ : PEmpty.{v + 1} ↦ p),
    Nonempty (IsLimit c) ∧ Nonempty (IsTerminal c.pt) := by
  let F := fun _ : PEmpty.{v + 1} ↦ p
  let := Slice.conicalProduct F
  refine ⟨_, ⟨productIsProduct F⟩, ⟨?_⟩⟩
  refine IsTerminal.ofUniqueHom (fun _ ↦ Pi.lift (fun j ↦ j.elim)) ?_
  intro _ _
  apply Pi.hom_ext
  intro j
  exact j.elim

theorem projection :
    IsRepresentableEquivalence ((Slice.terminalIdentity K B).from p) ↔
      IsRepresentableEquivalence p.projection :=
  Slice.equivalence_iff _

-- A tower can itself be formed over an object in the slice.
theorem iterated (D : ℕᵒᵖ ⥤ (Slice.sliced K B).Slice p)
    (h : ∀ n, K.isofibrations (D.map (homOfLE (Nat.le_succ n)).op).left.left) :
    HasConicalLimit SSet.{v} D ∧
    Nonempty (CreatesLimit D (Slice.domain (Slice.sliced K B) p)) :=
  ⟨(Slice.sliced (Slice.sliced K B) p).tower D h, ⟨Slice.createsTower D h⟩⟩

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

theorem css {A : CompleteSegalSpace.{v}} {x y : completeSegalSpaceInfinityCosmos.Slice A}
    (f : x ⟶ y) (hf : IsRepresentableEquivalence f.left) :
    IsRepresentableEquivalence f :=
  (Slice.equivalence_iff f).mpr hf

theorem qcat {A : SSet.QCat.{v}} {x y : quasicategoryInfinityCosmos.Slice A}
    (f : x ⟶ y) (hf : IsRepresentableEquivalence f) :
    IsRepresentableEquivalence f.left :=
  (Slice.equivalence_iff f).mp hf

end

end LeanFormalizations.SlicedCosmosTests
