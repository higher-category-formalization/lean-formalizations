module

import LeanFormalizations.InfinityCosmos.NativeRightKanIdentityInsertion
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Native identity insertion in the quasicategory cosmos

The regression uses [Mathlib's walking isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L32-L50)
and the [vertices of its nerve](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L134-L152)
by Johns Hopkins Category Theory Seminar and Arnoud van der Leer
(copyright (c) 2026 Johns Hopkins Category Theory Seminar).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

open CategoryTheory Bicategory Limits SimplicialCategory
open scoped Bicategory Simplicial

namespace LeanFormalizations.NativeRightKanIdentityInsertionTests

open InfinityCosmos HomotopyTwoCategory SSet

noncomputable section

private def walkingIso : QCat.{0} := ⟨coherentIso, inferInstanceAs (Quasicategory (nerve WalkingIso))⟩

private def point : QCat.{0} :=
  ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩⟩

private def projection : walkingIso ⟶ point := ObjectProperty.homMk (terminal.from coherentIso)

/-- The projection identifies the two distinct vertices of the coherent isomorphism. -/
theorem projection_not_isIso : ¬ IsIso projection := by
  intro h
  let p := (ObjectProperty.ι Quasicategory).map projection
  have hinj : Function.Injective (p.app (Opposite.op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  have he : p.app _ coherentIso.x₀ = p.app _ coherentIso.x₁ := by
    apply yonedaEquiv.symm.injective
    exact terminal.hom_ext _ _
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (hinj he))

/-- With the identity competitor and the right unitor as counit, the restricted native cone
is the restricted native comma cell. -/
theorem whiskerLeft_identityCompetitor :
    let K := quasicategoryInfinityCosmos.{0}
    let j := nativeIdentityInsertion K projection
    j.hom ◁ RightKanCounitComparison.commaCone K projection (𝟙 point) (𝟙 (of point))
      (ofHom projection) (ρ_ (ofHom projection)).hom (λ_ (𝟙 (of point))).inv =
      j.hom ◁ commaCell K (𝟙 point) projection := by
  dsimp only
  refine (whiskerLeft_commaCone_at_nativeIdentityInsertion quasicategoryInfinityCosmos projection
    (𝟙 (of point)) (ofHom projection) (ρ_ (ofHom projection)).hom (λ_ (𝟙 (of point))).inv).trans ?_
  refine Eq.trans ?_ (whisker_nativeIdentityInsertion quasicategoryInfinityCosmos projection).symm
  erw [whiskerLeft_inv_hom_assoc (ofHom projection) (λ_ (𝟙 (of point)))]

end

end LeanFormalizations.NativeRightKanIdentityInsertionTests
