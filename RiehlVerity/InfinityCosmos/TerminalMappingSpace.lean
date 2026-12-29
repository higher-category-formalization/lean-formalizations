module

public import RiehlVerity.InfinityCosmos.MappingSpace
public import RiehlVerity.InfinityCosmos.CommaPointCriterion
public import RiehlVerity.InfinityCosmos.SplitTrivialFibration
public import RiehlVerity.InfinityCosmos.CosmologicalComma
import all RiehlVerity.InfinityCosmos.CosmologicalGenericArrow
import RiehlVerity.InfinityCosmos.FamilyConeCategories
import RiehlVerity.InfinityCosmos.TrivialFibrationPullback
import RiehlVerity.InfinityCosmos.CommaMap

/-!
# Mapping spaces into a terminal element

[Elements Exercise 4.3.iv](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=131).
Pull the trivial fibration of 4.3.13 back along an arbitrary family.
For a point the resulting projection goes to the terminal object itself.
Any chosen center gives a contraction. Compare the actual path and
center under a cosmological functor, using the coherent walking isomorphism.

Mathlib [terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean)
by Kim Morrison and Bhavik Mehta (copyright 2019 Kim Morrison),
[preservation of terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Terminal.lean)
by Bhavik Mehta (copyright 2020),
[ordinary enrichment](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean)
by Joël Riou (copyright 2024), and
[isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright 2017 Kim Morrison). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet

universe v u w

namespace LeanFormalizations.InfinityCosmos.TerminalMappingSpace

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
    {T A : D} (K : InfinityCosmos D) (hT : IsTerminal T) (a t : T ⟶ A)

/-- The family of arrows into t projects by a trivial fibration. -/
theorem family {X : D} (x : X ⟶ A) (H : IsTerminalElement hT (ofHom t)) :
    K.isofibrations (commaP0 K x t) ∧ IsRepresentableEquivalence (commaP0 K x t) := by
  have p := (CommaPointCriterion.terminal_iff K hT t).mp H
  exact K.trivialFibration_of_isPullback (FamilyCones.from_universal K t x).2 p.1 p.2

local notation "M" => mappingSpace K hT a t

/-- Exercise 4.3.iv. The unique functor from the internal mapping space
to the terminal object is an equivalence and an isofibration. -/
theorem contractible (H : IsTerminalElement hT (ofHom t)) :
    K.isofibrations (hT.from M) ∧ IsRepresentableEquivalence (hT.from M) := by
  rw [hT.hom_ext (hT.from M) (commaP0 K a t)]
  exact family K hT t a H

/-- There is a center, and every center supports a coherent contraction. -/
theorem contraction (H : IsTerminalElement hT (ofHom t)) :
    Nonempty (T ⟶ M) ∧ ∀ s : T ⟶ M,
      ∃ d : SplitFiberHomotopy K (hT.from M), d.sectionMap = s := by
  obtain ⟨p, e⟩ := contractible K hT a t H
  obtain ⟨s, _⟩ := K.exists_section_of_trivialFibration p e
  exact ⟨⟨s⟩, fun z ↦ K.splitFiberHomotopy_of_section p e z (hT.hom_ext _ _)⟩

variable {E : Type w} [Category.{v} E] [SimplicialCategory E]
    {L : InfinityCosmos E} (F : CosmologicalFunctor K L)

local notation "G" => underlyingFunctor F.enriched
local notation "I" => SSet.coherentIso

set_option backward.isDefEq.respectTransparency false in
private theorem endpoints {X Y : D} (h : X ⟶ (K.cotensor I Y).obj) :
    let k := (G).map h ≫ (F.cotensorIso I Y).hom
    k ≫ L.coherentSourceEvaluation ((G).obj Y) = (G).map (h ≫ K.coherentSourceEvaluation Y) ∧
    k ≫ L.coherentTargetEvaluation ((G).obj Y) = (G).map (h ≫ K.coherentTargetEvaluation Y) := by
  intro k
  have ev (x : (I : SSet.{v}).obj (Opposite.op (SimplexCategory.mk 0))) :
      ((L.cotensor I ((G).obj Y)).homEquiv ((G).obj X) k).app _ x =
        (F.enriched.map X Y).app _ (((K.cotensor I Y).homEquiv X h).app _ x) :=
    congrArg (fun m ↦ m.app _ x) (F.cotensorIso_homEquiv I Y h)
  have vert (f : X ⟶ Y) :
      (F.enriched.map X Y).app _ (homEquiv' X Y f) =
        homEquiv' ((G).obj X) ((G).obj Y) ((G).map f) :=
    (congrArg (sHom ((G).obj X) ((G).obj Y)).unitHomEquiv
      (F.eHomEquiv_underlyingFunctor_map f)).symm
  constructor
  · apply (homEquiv' ((G).obj X) ((G).obj Y)).injective
    rw [← coherentSourceEvaluation_homEquiv, ev, coherentSourceEvaluation_homEquiv, vert]
  · apply (homEquiv' ((G).obj X) ((G).obj Y)).injective
    rw [← coherentTargetEvaluation_homEquiv, ev, coherentTargetEvaluation_homEquiv, vert]

set_option backward.isDefEq.respectTransparency false in
private theorem conjugate {X Y : E} (e : X ≅ Y) (h : X ⟶ (L.cotensor I X).obj) :
    let k := e.inv ≫ h ≫ (L.cotensor I X).postcompose (L.cotensor I Y) e.hom
    k ≫ L.coherentSourceEvaluation Y = e.inv ≫ h ≫ L.coherentSourceEvaluation X ≫ e.hom ∧
    k ≫ L.coherentTargetEvaluation Y = e.inv ≫ h ≫ L.coherentTargetEvaluation X ≫ e.hom := by
  intro k
  dsimp only [k, coherentSourceEvaluation, coherentTargetEvaluation]
  constructor <;> rw [Category.assoc, Category.assoc, ← SimplicialCotensor.restrict_postcompose,
    unit_postcompose]

set_option backward.isDefEq.respectTransparency false in
/-- Transport any given contraction. The new center is the image of the
old center under the comma comparison. The path is the image of the old
path under the cotensor comparison, conjugated by the same comma iso. -/
theorem transport (d : SplitFiberHomotopy K (hT.from M)) :
    let e := F.commaIso a t
    let Y := comma L ((G).map a) ((G).map t)
    ∃ ht : IsTerminal ((G).obj T), ∃ d' : SplitFiberHomotopy L (ht.from Y),
      d'.sectionMap = (G).map d.sectionMap ≫ e.hom ∧
      d'.homotopy = e.inv ≫ ((G).map d.homotopy ≫ (F.cotensorIso I M).hom) ≫
        (L.cotensor I ((G).obj M)).postcompose (L.cotensor I Y) e.hom := by
  intro e Y
  let := F.preservesTerminal
  let ht := IsTerminal.isTerminalObj (G) T hT
  let k := (G).map d.homotopy ≫ (F.cotensorIso I M).hom
  obtain ⟨i, j⟩ := endpoints K F d.homotopy
  obtain ⟨u, v⟩ := conjugate (L := L) e k
  refine ⟨ht, ⟨(G).map d.sectionMap ≫ e.hom, ht.hom_ext _ _,
    e.inv ≫ k ≫ (L.cotensor I ((G).obj M)).postcompose (L.cotensor I Y) e.hom,
    u.trans ?_, v.trans ?_, (L.isTerminal_cotensor ht I).hom_ext _ _⟩, rfl, rfl⟩
  · rw [← Category.assoc k, i, d.source, (G).map_id, Category.id_comp, Iso.inv_hom_id]
  · have he : e.inv ≫ (G).map (hT.from M) = ht.from Y := ht.hom_ext _ _
    rw [← Category.assoc k, j, d.target, (G).map_comp, Category.assoc,
      ← Category.assoc, he]

end LeanFormalizations.InfinityCosmos.TerminalMappingSpace
