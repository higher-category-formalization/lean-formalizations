module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.CategoricalGluing
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import LeanFormalizations.Quasicategories.EquivalenceCoreIsoClasses
import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Pullback invariance for quasicategories

This is the quasicategory comparison used in Emily Riehl and Dominic Verity,
[*Elements of ∞-Category Theory* (2022), Proposition 3.3.4, pp. 75–76](https://math.jhu.edu/~eriehl/elements.pdf#page=89).
After applying a simplicial function space functor and taking equivalence cores,
the two pullbacks are pullbacks of Kan complexes along fibrations. The Kan cospan
comparison gives the bijection on isomorphism classes required by the
postcomposition test for categorical equivalences.

The proof uses Mathlib's
[pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L49-L64),
[comparison with the chosen pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L191-L208),
[symmetry of pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L357-L358)
and [mapping preserved pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L793-L802)
by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Pullback projections of lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L173-L181),
[pullback extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L219-L225)
and [maps of chosen pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L256-L270)
are by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and Calle Sönne
(copyright (c) 2018 Kim Morrison).
[Internal hom and its right adjoint structure](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L74-L89)
are by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright (c) 2020 Kim Morrison).
[Preservation of limits by right adjoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Limits.lean#L354-L357)
is by Reid Barton and Johan Commelin (copyright (c) 2019 Reid Barton).
[Leibniz pullbacks with an initial source](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/PullbackObjObj.lean#L371-L391)
are by Joël Riou and Jack McKoen (copyright (c) 2025 Joël Riou).
[Quasicategorical function spaces](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Inner/PushoutProduct.lean#L151-L158)
are by Jack McKoen and Joël Riou (copyright (c) 2026 Jack McKoen).
[Fibrancy of the domain of a fibration over a fibrant object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/ModelCategory/IsCofibrant.lean#L95-L100)
is by Joël Riou (copyright (c) 2025 Joël Riou).
The [homotopy category functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L606-L613)
is by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and Emily Riehl).
The [isomorphism class functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/IsomorphismClasses.lean#L41-L52)
is by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov).
[Functoriality of composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Basic.lean#L39-L50)
is by Tim Baumann, Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison).
[Associativity of composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Basic.lean#L234-L241)
is by Stephen Morgan, Kim Morrison, Johannes Hölzl and Reid Barton
(copyright (c) 2017 Kim Morrison).
[Composition and cancellation of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L315-L360)
and [preservation of isomorphisms by functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L502-L504)
are by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).
[Isomorphisms as bijections in the category of types](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Types/Basic.lean#L424-L427)
are by Stephen Morgan, Kim Morrison, Johannes Hölzl and Dagur Asgeirsson
(copyright (c) 2017 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.InfinityCosmos

open Quasicategories

private theorem map_comparison_square {D E : Type*} [Category* D] [Category* E]
    (F : D ⥤ E) {W X Y Z : D}
    {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  simpa only [Functor.map_comp] using congrArg F.map h

set_option backward.isDefEq.respectTransparency false in
private theorem isofibration_ihom_map (L : SSet.{v})
    {X Y : SSet.{v}} [Y.Quasicategory] {f : X ⟶ Y} (hf : quasicategoryIsofibrations f) :
    quasicategoryIsofibrations ((ihom L).map f) :=
  quasicategoryIsofibrations_leibnizCotensor hf
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to L) f initialIsInitial)

private theorem bijective_hoIsoClasses_of_pullbackMap
    {C A B P C' A' B' P' : SSet.{v}}
    [C.Quasicategory] [A.Quasicategory] [B.Quasicategory] [P.Quasicategory]
    [C'.Quasicategory] [A'.Quasicategory] [B'.Quasicategory] [P'.Quasicategory]
    {g : C ⟶ A} {f : B ⟶ A} {g' : C' ⟶ A'} {f' : B' ⟶ A'}
    {πC : P ⟶ C} {πB : P ⟶ B} {πC' : P' ⟶ C'} {πB' : P' ⟶ B'}
    {r : C ⟶ C'} {p : A ⟶ A'} {q : B ⟶ B'} {m : P ⟶ P'}
    (sq : IsPullback πC πB g f) (sq' : IsPullback πC' πB' g' f')
    (hf : quasicategoryIsofibrations f) (hf' : quasicategoryIsofibrations f')
    (hleft : g ≫ p = r ≫ g') (hright : f ≫ p = q ≫ f')
    (hr : categoricalEquivalences r) (hp : categoricalEquivalences p)
    (hq : categoricalEquivalences q)
    (hπC : m ≫ πC' = πC ≫ r) (hπB : m ≫ πB' = πB ≫ q) :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map m) := by
  -- Taking cores gives Kan cospans with a fibration on the right.
  let I := equivalenceCoreFunctor.{v}
  let : (I.obj C).KanComplex := kanComplex_equivalenceCore C
  let : (I.obj A).KanComplex := kanComplex_equivalenceCore A
  let : (I.obj B).KanComplex := kanComplex_equivalenceCore B
  let : (I.obj C').KanComplex := kanComplex_equivalenceCore C'
  let : (I.obj A').KanComplex := kanComplex_equivalenceCore A'
  let : (I.obj B').KanComplex := kanComplex_equivalenceCore B'
  let : Fibration (I.map f) := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations f hf
  let : Fibration (I.map f') := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations f' hf'
  have s : IsPullback (I.map πB) (I.map πC) (I.map f) (I.map g) :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations sq hf).flip
  have s' : IsPullback (I.map πB') (I.map πC') (I.map f') (I.map g') :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations sq' hf').flip
  let n := pullback.map (I.map f) (I.map g) (I.map f') (I.map g')
    (I.map q) (I.map r) (I.map p) (map_comparison_square I hright) (map_comparison_square I hleft)
  have hn : HasSimplicialHomotopyInverse n :=
    hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (I.map r) (I.map q) (I.map p)
      (map_comparison_square I hleft.symm) (map_comparison_square I hright.symm)
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hr)
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hq)
      (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences hp)
  -- Compare the supplied core map with the map of chosen Kan pullbacks.
  have comm : I.map m ≫ s'.isoPullback.hom = s.isoPullback.hom ≫ n := by
    apply pullback.hom_ext
    · simp only [Category.assoc, n, pullback.map, pullback.lift_fst]
      rw [s'.isoPullback_hom_fst, s.isoPullback_hom_fst_assoc]
      exact map_comparison_square I hπB
    · simp only [Category.assoc, n, pullback.map, pullback.lift_snd]
      rw [s'.isoPullback_hom_snd, s.isoPullback_hom_snd_assoc]
      exact map_comparison_square I hπC
  let : Fibration (pullback.snd (I.map f) (I.map g)) :=
    kanFibration_pullback_snd (I.map f) (I.map g)
  let : Fibration (pullback.snd (I.map f') (I.map g')) :=
    kanFibration_pullback_snd (I.map f') (I.map g')
  let : (Limits.pullback (I.map f) (I.map g)).KanComplex :=
    isFibrant_of_fibration (pullback.snd (I.map f) (I.map g))
  let : (Limits.pullback (I.map f') (I.map g')).KanComplex :=
    isFibrant_of_fibration (pullback.snd (I.map f') (I.map g'))
  let F := hoFunctor ⋙ isomorphismClasses
  let : IsIso (F.map n) :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_hoIsoClasses_of_kanHomotopyInverse hn)
  let : IsIso (F.map s.isoPullback.hom) := F.map_isIso s.isoPullback.hom
  let : IsIso (F.map s'.isoPullback.hom) := F.map_isIso s'.isoPullback.hom
  have : IsIso (F.map (I.map m) ≫ F.map s'.isoPullback.hom) := by
    rw [map_comparison_square F comm]
    infer_instance
  let : IsIso (F.map (I.map m)) := IsIso.of_isIso_comp_right _ (F.map s'.isoPullback.hom)
  -- The core inclusions induce bijections on isomorphism classes.
  let i : I.obj P ⟶ P := (equivalenceCore P).ι
  let i' : I.obj P' ⟶ P' := (equivalenceCore P').ι
  let : IsIso (F.map i) :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_hoIsoClasses_equivalenceCore_inclusion P)
  let : IsIso (F.map i') :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_hoIsoClasses_equivalenceCore_inclusion P')
  have naturality : i ≫ m = I.map m ≫ i' := (equivalenceCoreMap_ι m).symm
  have : IsIso (F.map i ≫ F.map m) := by
    rw [map_comparison_square F naturality]
    infer_instance
  exact (CategoryTheory.isIso_iff_bijective _).1 (IsIso.of_isIso_comp_left (F.map i) (F.map m))

/-- A comparison of pullbacks of quasicategories is a categorical equivalence when
the three vertical maps are categorical equivalences and the two right legs are isofibrations. -/
theorem categoricalEquivalences_of_pullbackMap
    {C A B P C' A' B' P' : SSet.{v}}
    [C.Quasicategory] [A.Quasicategory] [C'.Quasicategory] [A'.Quasicategory]
    {g : C ⟶ A} {f : B ⟶ A} {g' : C' ⟶ A'} {f' : B' ⟶ A'}
    {πC : P ⟶ C} {πB : P ⟶ B} {πC' : P' ⟶ C'} {πB' : P' ⟶ B'}
    {r : C ⟶ C'} {p : A ⟶ A'} {q : B ⟶ B'} {m : P ⟶ P'}
    (sq : IsPullback πC πB g f) (sq' : IsPullback πC' πB' g' f')
    (hf : quasicategoryIsofibrations f) (hf' : quasicategoryIsofibrations f')
    (hleft : g ≫ p = r ≫ g') (hright : f ≫ p = q ≫ f')
    (hr : categoricalEquivalences r) (hp : categoricalEquivalences p)
    (hq : categoricalEquivalences q)
    (hπC : m ≫ πC' = πC ≫ r) (hπB : m ≫ πB' = πB ≫ q) :
    categoricalEquivalences m := by
  let : InnerFibration f := ((quasicategoryIsofibrations_iff f).1 hf).1
  let : InnerFibration f' := ((quasicategoryIsofibrations_iff f').1 hf').1
  let : B.Quasicategory := quasicategory_of_innerFibration f
  let : B'.Quasicategory := quasicategory_of_innerFibration f'
  let : P.Quasicategory := (quasicategory_and_isofibration_of_isPullback sq.flip hf).1
  let : P'.Quasicategory := (quasicategory_and_isofibration_of_isPullback sq'.flip hf').1
  apply (categoricalEquivalences_iff_postcomposition m).2
  intro L
  let F := ihom L
  exact bijective_hoIsoClasses_of_pullbackMap (F.map_isPullback sq) (F.map_isPullback sq')
    (isofibration_ihom_map L hf) (isofibration_ihom_map L hf')
    (map_comparison_square F hleft) (map_comparison_square F hright)
    (hr.ihom_map L) (hp.ihom_map L) (hq.ihom_map L)
    (map_comparison_square F hπC) (map_comparison_square F hπB)

end LeanFormalizations.InfinityCosmos
