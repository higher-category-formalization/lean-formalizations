module

public import LeanFormalizations.InfinityCosmos.Basic

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Cotensor restriction isofibrations

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Definition 1.2.1(i)–(ii)](https://math.jhu.edu/~eriehl/elements.pdf#page=29).
In any ∞-cosmos, the cotensor of a terminal object is terminal.
The restriction along a monomorphism of simplicial weights is therefore the
Leibniz cotensor of the map to the terminal object followed by an isomorphism.
For the boundary inclusion of the standard 1-simplex this gives the
restriction isofibration in [Definition 3.2.1](https://math.jhu.edu/~eriehl/elements.pdf#page=82).

The proof uses Mathlib's
[conical terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalTerminal.lean#L22-L29)
and [preservation of conical limits by enriched representables](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L51-L68)
by Jon Eugster, Dagur Asgeirsson and Emily Riehl (copyright (c) 2025 Jon Eugster).
The [enriched coyoneda functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
and [simplicial hom](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L57-L58)
are by Joël Riou (copyright (c) 2024 Joël Riou).
The [image of a terminal object under a preserving functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Terminal.lean#L46-L49)
is by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta).

The [chosen terminal object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Terminal.lean#L96-L104),
[terminality from unique maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L78-L86),
[maps to terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L109-L117)
and [isomorphisms between terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L301-L307)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
The [equivalence inverse law](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L247)
is by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).

The [pullback square of the chosen pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L151-L154)
and [pullback of an isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L141-L145)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
The [first projection of a pullback lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L173-L176)
is by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and Calle Sönne
(copyright (c) 2018 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits SimplicialCategory

universe v u

namespace LeanFormalizations.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable (K : InfinityCosmos C)

/-- The chosen cotensor of a terminal object by any simplicial set is terminal. -/
noncomputable def isTerminal_cotensor {T : C} (hT : IsTerminal T) (I : SSet.{v}) :
    IsTerminal (K.cotensor I T).obj := by
  let : HasConicalTerminal SSet.{v} C := K.terminal
  let hHom (X : C) : IsTerminal (sHom X T) :=
    IsTerminal.isTerminalObj (eCoyoneda SSet.{v} X) T hT
  refine IsTerminal.ofUniqueHom
    (fun X ↦ ((K.cotensor I T).homEquiv X).symm ((hHom X).from I)) ?_
  intro X f
  apply ((K.cotensor I T).homEquiv X).injective
  rw [Equiv.apply_symm_apply]
  exact (hHom X).hom_ext _ _

/-- The actual cotensor restriction along a monomorphism of weights is an isofibration. -/
theorem isofibration_cotensor_restrict (A : C) {I J : SSet.{v}} (i : I ⟶ J) [Mono i] :
    K.isofibrations ((K.cotensor J A).restrict (K.cotensor I A) i) := by
  let : HasConicalTerminal SSet.{v} C := K.terminal
  let T := ⊤_ C
  let hT : IsTerminal T := terminalIsTerminal
  let f : A ⟶ T := hT.from A
  have hf : K.isofibrations f := K.isofibration_to_terminal hT f
  let postcomp := (K.cotensor I A).postcompose (K.cotensor I T) f
  let terminalRestrict := (K.cotensor J T).restrict (K.cotensor I T) i
  let : HasPullback postcomp terminalRestrict := (K.leibnizPullback i f hf).toHasLimit
  have : IsIso terminalRestrict :=
    isIso_of_isTerminal (K.isTerminal_cotensor hT J) (K.isTerminal_cotensor hT I) terminalRestrict
  have : IsIso (pullback.fst postcomp terminalRestrict) :=
    (IsPullback.of_hasPullback postcomp terminalRestrict).isIso_fst_of_isIso
  simpa only [postcomp, terminalRestrict, SimplicialCotensor.leibnizMap, pullback.lift_fst] using
    K.isofibration_comp (K.isofibration_leibnizMap i f hf)
      (K.isofibration_of_isIso (pullback.fst postcomp terminalRestrict))

end LeanFormalizations.InfinityCosmos
