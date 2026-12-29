module

public import RiehlVerity.InfinityCosmos.CommaMap
public import RiehlVerity.InfinityCosmos.PullbackInvariance
public import RiehlVerity.InfinityCosmos.RepresentableEquivalenceOfInverse
public import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction
public import RiehlVerity.InfinityCosmos.SmotheringEquivalences

/-!
# Equivalences of comma ∞-categories

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.4.5, pp. 77–78](https://math.jhu.edu/~eriehl/elements.pdf#page=91).
A map of cospans given by representable equivalences induces a representable equivalence
of their comma ∞-categories. Proposition 3.3.4 applies to the comma pullback squares
because the ordered endpoint pairs are isofibrations and all three induced maps on the
pullback diagrams are equivalences.

The product proof uses Mathlib's
[binary product maps and projection formulas](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L126-L156)
and [terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Terminal.lean#L96-L111)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison),
[binary products as pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L50-L58)
by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison), and
[conical terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalTerminal.lean#L22-L29)
by Dagur Asgeirsson, Jon Eugster and Emily Riehl (copyright (c) 2025 Jon Eugster).
The identity calculation uses
[functoriality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Basic.lean#L40-L49)
by Tim Baumann, Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison), and
[morphism properties containing identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L42-L48)
by Andrew Yang, Joël Riou and Aras Ergus (copyright (c) 2022 Andrew Yang).
The cotensor proof uses the
[unit and counit of an adjoint equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L252)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable {A B C A' B' C' : D}

/-- The binary product of representable equivalences is a representable equivalence. -/
theorem isRepresentableEquivalence_prodMap (K : InfinityCosmos D) [HasBinaryProducts D]
    {r : A ⟶ A'} {q : B ⟶ B'} (hr : IsRepresentableEquivalence r)
    (hq : IsRepresentableEquivalence q) : IsRepresentableEquivalence (prod.map r q) := by
  let : HasConicalTerminal SSet.{v} D := K.terminal
  have hid : IsRepresentableEquivalence (𝟙 (⊤_ D)) := by
    intro X
    rw [CategoryTheory.Functor.map_id]
    exact SSet.categoricalEquivalences.id_mem _
  exact isRepresentableEquivalence_of_pullbackMap K
    (IsPullback.of_hasBinaryProduct' A B) (IsPullback.of_hasBinaryProduct' A' B')
    (K.isofibration_to_terminal terminalIsTerminal _)
    (K.isofibration_to_terminal terminalIsTerminal _)
    (terminal.hom_ext _ _) (terminal.hom_ext _ _) hr hid hq
    (prod.map_fst r q) (prod.map_snd r q)

/-- Cotensoring by a fixed simplicial set preserves representable equivalences. -/
theorem isRepresentableEquivalence_cotensorPostcompose (K : InfinityCosmos D) (J : SSet.{v}) {p : A ⟶ A'}
    (hp : IsRepresentableEquivalence p) :
    IsRepresentableEquivalence ((K.cotensor J A).postcompose (K.cotensor J A') p) := by
  let e := mapEquivalence (SimplicialCotensor.action (K.cotensor J))
    (equivalenceOfRepresentableEquivalence K hp)
  have h : e.hom = ofHom ((K.cotensor J A).postcompose (K.cotensor J A') p) :=
    SimplicialCotensor.action_map (K.cotensor J) p
  apply (isRepresentableEquivalence_iff_exists_inverse K _).2
  exact ⟨e.inv, ⟨h ▸ e.unit⟩, ⟨h ▸ e.counit⟩⟩

/-- A map of cospans whose vertical maps are representable equivalences induces a
representable equivalence of their comma ∞-categories (Elements, Proposition 3.4.5). -/
theorem isRepresentableEquivalence_commaMap (K : InfinityCosmos D)
    (f : B ⟶ A) (g : C ⟶ A) (f' : B' ⟶ A') (g' : C' ⟶ A')
    (r : C ⟶ C') (p : A ⟶ A') (q : B ⟶ B')
    (hg : g ≫ p = r ≫ g') (hf : f ≫ p = q ≫ f')
    (hr : IsRepresentableEquivalence r) (hp : IsRepresentableEquivalence p)
    (hq : IsRepresentableEquivalence q) :
    IsRepresentableEquivalence (commaMap K f g f' g' r p q hg hf) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  exact isRepresentableEquivalence_of_pullbackMap K
    (comma_isPullback K f g) (comma_isPullback K f' g')
    (K.isofibration_intervalEndpointPair_of_cosmos A)
    (K.isofibration_intervalEndpointPair_of_cosmos A')
    (commaBaseMap_naturality K f g f' g' r p q hg hf) (intervalEndpointPair_postcompose K p)
    (isRepresentableEquivalence_prodMap K hr hq) (isRepresentableEquivalence_prodMap K hp hp)
    (isRepresentableEquivalence_cotensorPostcompose K Δ[1] hp)
    (commaMap_projection K f g f' g' r p q hg hf) (commaMap_toInterval K f g f' g' r p q hg hf)

end LeanFormalizations.InfinityCosmos
