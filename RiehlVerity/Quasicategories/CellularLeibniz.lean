module

public import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
public import LeanFormalizations.InfinityCosmos.LeibnizCotensor
public import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

import LeanFormalizations.InfinityCosmos.CoherentEndpointPushoutProduct
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Leibniz exponentials with cellular weights

Emily Riehl and Dominic Verity, *Elements of ∞-Category Theory*,
[1.1.29](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=25) and
[D.5.2](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=534).
The [C.2.4](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=467) hypothesis is a transfinite composite
of pushouts of coproducts of inner horns and the source inclusion into the walking
isomorphism. We derive left lifting against isofibrations before using the
categorical anodyne restriction theorem. The coproduct and ordinal sizes are independent.

Mathlib's [inner horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/InnerFibration.lean#L33-L35)
are by Jack McKoen (copyright 2026 Jack McKoen).
[Pushouts and coproducts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L635)
are by Andrew Yang and Joël Riou (copyright 2022 Andrew Yang).
[Transfinite composites](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/TransfiniteComposition.lean#L337-L348)
and [lifting](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/SmallObject/TransfiniteCompositionLifting.lean#L279-L281)
are by Joël Riou (copyright 2024 Joël Riou). Apache-2.0 is reproduced in
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory MorphismProperty MonoidalClosed MonoidalCategory

universe w t u

namespace SSet

/-- A cell complex on the two families of isofibration tests, without retract closure. -/
abbrev isofibrationTestCells : MorphismProperty SSet.{u} :=
  transfiniteCompositions.{w} (coproducts.{t} isofibrationTests.{u}).pushouts

/-- Every cell presentation gives left lifting against all quasicategory isofibrations. -/
theorem isofibrationTestCells_le_llp :
    isofibrationTestCells.{w,t,u} ≤ quasicategoryIsofibrations.llp := by
  intro X Y i hi
  obtain ⟨J, _, _, _, _, hJ⟩ := (transfiniteCompositions_iff _ _).mp hi
  rw [← rlp_isofibrationTests]
  exact isofibrationTests.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp J i hJ

variable {X Y A B : SSet.{u}} {i : X ⟶ Y} {p : A ⟶ B} [B.Quasicategory]

/-- D.5.2(i). The Leibniz product with the coherent source lifts against an isofibration. -/
theorem hasLiftingProperty_pushoutProduct_coherentSource [Mono i]
    (hp : quasicategoryIsofibrations p)
    (sq : (curriedTensor SSet).PushoutObjObj i coherentIso.sourceInclusion.{u}) :
    HasLiftingProperty sq.ι p :=
  categoricalFibrations_of_quasicategoryIsofibrations hp _
    (categoricalAnodyneExtensions_coherentSource_pushoutProduct sq)

/-- D.5.2(iv). Cellularity already implies the needed monomorphism and equivalence. -/
theorem rlp_monomorphisms_leibnizCotensor_of_cells
    (hi : isofibrationTestCells.{w,t,u} i) (hp : quasicategoryIsofibrations p)
    (sq : internalHom.PullbackObjObj i p) : (monomorphisms SSet).rlp sq.π :=
  (quasicategoryIsofibrations_llp_le_categoricalAnodyneExtensions i
    (isofibrationTestCells_le_llp i hi)).rlp_pullbackObjObjπ
      (categoricalFibrations_of_quasicategoryIsofibrations hp) sq

/-- 1.1.29. Either a trivial fibration or a cellular weight suffices. -/
theorem rlp_monomorphisms_leibnizCotensor_of_trivial_or_cells [Mono i]
    (hp : quasicategoryIsofibrations p)
    (h : (monomorphisms SSet).rlp p ∨ isofibrationTestCells.{w,t,u} i)
    (sq : internalHom.PullbackObjObj i p) : (monomorphisms SSet).rlp sq.π :=
  h.elim (fun ht ↦ rlp_monomorphisms_leibnizCotensor ht sq)
    (fun hi ↦ rlp_monomorphisms_leibnizCotensor_of_cells hi hp sq)

end SSet
