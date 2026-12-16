module

public import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
public import LeanFormalizations.InfinityCosmos.Basic
public import LeanFormalizations.InfinityCosmos.QuasicategoryPullbackInvariance

/-!
# Pullback invariance in an ∞-cosmos

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Proposition 3.3.4, pp. 75–76](https://math.jhu.edu/~eriehl/elements.pdf#page=89).
Conicality sends each pullback square to a pullback of quasicategories under
every simplicial representable. The quasicategory comparison then proves that
the original map is a representable equivalence.

The proof uses Mathlib's
[pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L49-L64),
[symmetry of pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L357-L358)
and [mapping preserved pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L793-L802)
by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Functoriality of commutative squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/CommSq.lean#L147-L154)
is by Kim Morrison and Joël Riou (copyright (c) 2022 Kim Morrison).
[Conical pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalPullbacks.lean#L25-L28)
and [their preservation by representables](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L51-L58)
are by Dagur Asgeirsson, Jon Eugster and Emily Riehl (copyright (c) 2025 Jon Eugster).
The [enriched representable](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
is by Joël Riou (copyright (c) 2024 Joël Riou).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

/-- The comparison of pullbacks induced by equivalences of the cospan objects is
a representable equivalence (Elements, Proposition 3.3.4). -/
theorem isRepresentableEquivalence_of_pullbackMap
    {D : Type u} [Category.{v} D] [SimplicialCategory D] (K : InfinityCosmos D)
    {C A B P C' A' B' P' : D}
    {g : C ⟶ A} {f : B ⟶ A} {g' : C' ⟶ A'} {f' : B' ⟶ A'}
    {πC : P ⟶ C} {πB : P ⟶ B} {πC' : P' ⟶ C'} {πB' : P' ⟶ B'}
    {r : C ⟶ C'} {p : A ⟶ A'} {q : B ⟶ B'} {m : P ⟶ P'}
    (sq : IsPullback πC πB g f) (sq' : IsPullback πC' πB' g' f')
    (hf : K.isofibrations f) (hf' : K.isofibrations f')
    (hleft : g ≫ p = r ≫ g') (hright : f ≫ p = q ≫ f')
    (hr : IsRepresentableEquivalence r) (hp : IsRepresentableEquivalence p)
    (hq : IsRepresentableEquivalence q)
    (hπC : m ≫ πC' = πC ≫ r) (hπB : m ≫ πB' = πB ≫ q) :
    IsRepresentableEquivalence m := by
  intro X
  let F := eCoyoneda SSet.{v} X
  let : HasConicalPullback SSet.{v} f g := K.pullback f g hf
  let : HasConicalPullback SSet.{v} f' g' := K.pullback f' g' hf'
  let : (F.obj C).Quasicategory := K.functorSpaceQuasicategory X C
  let : (F.obj A).Quasicategory := K.functorSpaceQuasicategory X A
  let : (F.obj C').Quasicategory := K.functorSpaceQuasicategory X C'
  let : (F.obj A').Quasicategory := K.functorSpaceQuasicategory X A'
  exact categoricalEquivalences_of_pullbackMap (F.map_isPullback sq.flip).flip
    (F.map_isPullback sq'.flip).flip (K.representable_isofibration X hf)
    (K.representable_isofibration X hf')
    (F.map_commSq (CommSq.mk hleft)).w (F.map_commSq (CommSq.mk hright)).w
    (hr X) (hp X) (hq X)
    (F.map_commSq (CommSq.mk hπC)).w (F.map_commSq (CommSq.mk hπB)).w

end LeanFormalizations.InfinityCosmos
