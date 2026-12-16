module

import LeanFormalizations.InfinityCosmos.PrescribedExtensionTowers
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# A tower of triangle fillers

The initial parameter is the entire core of diagrams on a boundary. Each step
adjoins one more filler for the same boundary. The old fillers are part of the
next parameter and the comparison postcomposes all of them. In particular the
second projection uses the preceding comparison at every stage.

Mathlib APIs used under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Inverse sequences][sequence] by Joël Riou, copyright (c) 2024 Joël Riou.
* [Pullback maps][pullback] by Kim Morrison, Markus Himmel, Bhavik Mehta,
  Andrew Yang, Emily Riehl and Calle Sönne, copyright (c) 2018 Kim Morrison.
* [Pullback squares][square] by Kim Morrison, Joël Riou and Calle Sönne,
  copyright (c) 2022 Kim Morrison.
* [Simplex boundaries][boundary] by Johan Commelin, Kim Morrison and Adam Topaz,
  copyright (c) 2021 Kim Morrison.

[sequence]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/OfSequence.lean#L154-L185
[pullback]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L263-L269
[square]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L152-L154
[boundary]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L38-L44
-/

open CategoryTheory Limits SimplicialCategory Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.PrescribedExtensionTowersTests
open SSet Quasicategories CompleteSegalSpaces

noncomputable section

universe u

variable {A B Q Q' : SSet.{u}}

/-- A parameter comparison and two compatible families of boundaries. -/
private structure Stage (A : SSet.{u}) (m : Q ⟶ Q') where
  X : SSet.{u}
  Y : SSet.{u}
  g : X ⟶ Y
  b : X ⟶ extensionCore A Q
  b' : Y ⟶ extensionCore A Q'
  w : b ≫ extensionCorePostcomp A m = g ≫ b'

variable (i : A ⟶ B) (m : Q ⟶ Q')

private def comparison (s : Stage A m) :
    prescribedExtensions i s.b ⟶ prescribedExtensions i s.b' :=
  pullback.map _ _ _ _ (extensionCorePostcomp B m) s.g (extensionCorePostcomp A m)
    (extensionCoreRestriction_naturality i m) s.w

private theorem comparison_snd (s : Stage A m) :
    comparison i m s ≫ pullback.snd _ _ =
      pullback.snd (extensionCoreRestriction i Q) s.b ≫ s.g := by
  simp [comparison, pullback.map]

private theorem comparison_fst (s : Stage A m) :
    comparison i m s ≫ pullback.fst _ _ =
      pullback.fst (extensionCoreRestriction i Q) s.b ≫ extensionCorePostcomp B m := by
  simp [comparison, pullback.map]

/-- Remember the boundary and add one more filler for it. -/
private def addFiller (s : Stage A m) : Stage A m where
  X := prescribedExtensions i s.b
  Y := prescribedExtensions i s.b'
  g := comparison i m s
  b := pullback.snd _ _ ≫ s.b
  b' := pullback.snd _ _ ≫ s.b'
  w := by rw [Category.assoc, s.w, ← Category.assoc, ← comparison_snd, Category.assoc]

private def stages : ℕ → Stage A m
  | 0 => ⟨_, _, extensionCorePostcomp A m, 𝟙 _, 𝟙 _, by simp⟩
  | n + 1 => addFiller i m (stages n)

private def sourceTower : ℕᵒᵖ ⥤ SSet.{u} :=
  Functor.ofOpSequence (X := fun n => (stages i m n).X)
    (fun n => pullback.snd (extensionCoreRestriction i Q) (stages i m n).b)

private def targetTower : ℕᵒᵖ ⥤ SSet.{u} :=
  Functor.ofOpSequence (X := fun n => (stages i m n).Y)
    (fun n => pullback.snd (extensionCoreRestriction i Q') (stages i m n).b')

private theorem source_map (n : ℕ) :
    (sourceTower i m).map (homOfLE (Nat.le_add_right n 1)).op =
      pullback.snd (extensionCoreRestriction i Q) (stages i m n).b :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

private theorem target_map (n : ℕ) :
    (targetTower i m).map (homOfLE (Nat.le_add_right n 1)).op =
      pullback.snd (extensionCoreRestriction i Q') (stages i m n).b' :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

private def towerMap : sourceTower i m ⟶ targetTower i m :=
  NatTrans.ofOpSequence (fun n => (stages i m n).g) (by
    intro n
    rw [source_map, target_map]
    exact (comparison_snd i m (stages i m n)).symm)

variable [Mono i] [Q.Quasicategory] [Q'.Quasicategory]

private def step (hm : categoricalEquivalences m) (n : ℕ) :
    PrescribedExtensionTowerStep (towerMap i m) n where
  A := A
  B := B
  Q := Q
  Q' := Q'
  i := i
  mono_i := inferInstance
  quasicategory_Q := inferInstance
  quasicategory_Q' := inferInstance
  m := m
  hm := hm
  b := (stages i m n).b
  b' := (stages i m n).b'
  f := pullback.fst (extensionCoreRestriction i Q) (stages i m n).b
  f' := pullback.fst (extensionCoreRestriction i Q') (stages i m n).b'
  pullback_F := by rw [source_map]; exact IsPullback.of_hasPullback _ _
  pullback_G := by rw [target_map]; exact IsPullback.of_hasPullback _ _
  boundary_naturality := (stages i m n).w
  full_naturality := (comparison_fst i m (stages i m n)).symm

/-- The limit of the finite lists of fillers, allowing the common boundary to vary. -/
theorem compareFillers (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (limMap (towerMap i m)) :=
  hasSimplicialHomotopyInverse_limMap_of_prescribedExtensionTowers (towerMap i m)
    (step i m hm) (kanComplex_equivalenceCore ((ihom A).obj Q))
    (kanComplex_equivalenceCore ((ihom A).obj Q'))
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.ihom_map A))

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- Compare countably many triangle fillers along the coherent nerve on a simplicial hom. -/
theorem nerveTriangleTower (U V : QCat.{0}) :
    HasSimplicialHomotopyInverse (limMap (towerMap (boundary.{0} 2).ι
      (coherentNerveCosmologicalFunctor.enriched.map U V))) := by
  let : Quasicategory (sHom U V) := quasicategoryInfinityCosmos.functorSpaceQuasicategory U V
  let : Quasicategory (sHom (coherentNerveCosmologicalFunctor.enriched.obj U)
      (coherentNerveCosmologicalFunctor.enriched.obj V)) :=
    completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory _ _
  exact compareFillers _ _ (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V)

end

end LeanFormalizations.PrescribedExtensionTowersTests
