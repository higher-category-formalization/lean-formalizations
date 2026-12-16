module

public import LeanFormalizations.InfinityCosmos.CosmologicalFunctor
public import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.KanPullbackCospans
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Comparison of prescribed extensions

One free attachment in [Directed Type Theory, Phase II 3a I, §4][dtt-cosmos]
restricts diagrams from a simplex to its boundary. Riehl–Verity, [*Elements of
∞-Category Theory*, Proposition 6.2.8, display (6.2.9)][elements] gives the
underlying restriction shape. We use the equivalence cores of the actual
restriction along any simplicial monomorphism. A categorical equivalence of
targets induces a simplicial homotopy equivalence of the actual pullbacks
over any Kan parameter. For a cosmological functor the hypothesis concerns
only its simplicial hom at the two selected objects.

We use the Mathlib APIs below under the Apache-2.0 license.

* [Internal hom][mathlib-closed] and [precomposition][mathlib-pre] by Kim Morrison,
  Bhavik Mehta, Daniel Carranza and Joël Riou. Copyright (c) 2020 Kim Morrison.
* [Pullback map][mathlib-pullback] by Kim Morrison, Markus Himmel, Bhavik Mehta,
  Andrew Yang, Emily Riehl and Calle Sönne. Copyright (c) 2018 Kim Morrison.
* [Simplex boundary][mathlib-boundary] by Johan Commelin, Kim Morrison and Adam Topaz.
  Copyright (c) 2021 Kim Morrison.

[dtt-cosmos]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
[elements]: https://math.jhu.edu/~eriehl/elements.pdf#page=204
[mathlib-closed]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L70-L83
[mathlib-pre]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L237-L248
[mathlib-pullback]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L263-L269
[mathlib-boundary]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L38-L44
-/

public section

open CategoryTheory Limits MonoidalClosed HomotopicalAlgebra SimplicialCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace LeanFormalizations.Quasicategories

open SSet

/-- The core of the simplicial function space of diagrams of shape `A` in `Q`. -/
abbrev extensionCore (A Q : SSet.{u}) : SSet.{u} := equivalenceCore ((ihom A).obj Q)

variable {A B Q Q' T : SSet.{u}}

/-- Restriction of diagrams along `i`, on their equivalence cores. -/
abbrev extensionCoreRestriction (i : A ⟶ B) (Q : SSet.{u}) :
    extensionCore B Q ⟶ extensionCore A Q :=
  equivalenceCoreMap ((pre i).app Q)

/-- Postcomposition of diagrams with `m`, on their equivalence cores. -/
abbrev extensionCorePostcomp (A : SSet.{u}) (m : Q ⟶ Q') :
    extensionCore A Q ⟶ extensionCore A Q' :=
  equivalenceCoreMap ((ihom A).map m)

/-- Restriction and postcomposition commute on the cores of function spaces. -/
@[reassoc]
theorem extensionCoreRestriction_naturality (i : A ⟶ B) (m : Q ⟶ Q') :
    extensionCoreRestriction i Q ≫ extensionCorePostcomp A m =
      extensionCorePostcomp B m ≫ extensionCoreRestriction i Q' := by
  change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
    equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg equivalenceCoreFunctor.map ((pre i).naturality m).symm

/-- Restriction along a simplicial monomorphism into a quasicategory is a Kan fibration
on the cores of the function spaces. -/
theorem fibration_extensionCoreRestriction (i : A ⟶ B) [Mono i] (Q : SSet.{u})
    [Q.Quasicategory] : Fibration (extensionCoreRestriction i Q) :=
  fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
    (quasicategoryIsofibrations_pre_of_mono i Q)

/-- The space of extensions whose restrictions are prescribed by `b` over `T`. -/
noncomputable abbrev prescribedExtensions (i : A ⟶ B) (b : T ⟶ extensionCore A Q) : SSet.{u} :=
  pullback (extensionCoreRestriction i Q) b

/-- The comparison of extension spaces induced by postcomposition over the identity of `T`. -/
@[expose]
noncomputable def prescribedExtensionMap (i : A ⟶ B) (m : Q ⟶ Q')
    (b : T ⟶ extensionCore A Q) :
    prescribedExtensions i b ⟶ prescribedExtensions i (b ≫ extensionCorePostcomp A m) :=
  pullback.map (extensionCoreRestriction i Q) b (extensionCoreRestriction i Q')
    (b ≫ extensionCorePostcomp A m) (extensionCorePostcomp B m) (𝟙 T) (extensionCorePostcomp A m)
    (extensionCoreRestriction_naturality i m) (Category.id_comp _).symm

/-- On extensions, the comparison postcomposes the full diagram with `m`. -/
@[reassoc (attr := simp)]
theorem prescribedExtensionMap_fst (i : A ⟶ B) (m : Q ⟶ Q') (b : T ⟶ extensionCore A Q) :
    prescribedExtensionMap i m b ≫
        pullback.fst (extensionCoreRestriction i Q') (b ≫ extensionCorePostcomp A m) =
      pullback.fst (extensionCoreRestriction i Q) b ≫ extensionCorePostcomp B m := by
  simp [prescribedExtensionMap, pullback.map]

/-- On the parameter of the prescription, the comparison is over the identity. -/
@[reassoc (attr := simp)]
theorem prescribedExtensionMap_snd (i : A ⟶ B) (m : Q ⟶ Q') (b : T ⟶ extensionCore A Q) :
    prescribedExtensionMap i m b ≫
        pullback.snd (extensionCoreRestriction i Q') (b ≫ extensionCorePostcomp A m) =
      pullback.snd (extensionCoreRestriction i Q) b := by
  simp [prescribedExtensionMap, pullback.map]

/-- Postcomposition by a categorical equivalence induces a simplicial homotopy equivalence
on the total spaces of prescribed extensions over a Kan parameter. The restriction legs of
the cospans are Kan fibrations by `fibration_extensionCoreRestriction`. -/
theorem hasSimplicialHomotopyInverse_prescribedExtensionMap
    [Q.Quasicategory] [Q'.Quasicategory] [T.KanComplex]
    (i : A ⟶ B) [Mono i] (m : Q ⟶ Q') (b : T ⟶ extensionCore A Q)
    (hm : categoricalEquivalences m) : HasSimplicialHomotopyInverse (prescribedExtensionMap i m b) := by
  let : (extensionCore A Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore B Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore A Q').KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore B Q').KanComplex := kanComplex_equivalenceCore _
  let : Fibration (extensionCoreRestriction i Q) := fibration_extensionCoreRestriction i Q
  let : Fibration (extensionCoreRestriction i Q') := fibration_extensionCoreRestriction i Q'
  refine hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans (𝟙 T)
    (extensionCorePostcomp B m) (extensionCorePostcomp A m) (Category.id_comp _)
    (extensionCoreRestriction_naturality i m).symm ?_ ?_ ?_
  · refine ⟨𝟙 T, ?_, ?_⟩ <;> rw [Category.id_comp] <;>
      exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · exact hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.ihom_map B)
  · exact hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hm.ihom_map A)

end LeanFormalizations.Quasicategories

namespace LeanFormalizations.CosmologicalFunctor

open SSet Quasicategories

variable {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D]
  [SimplicialCategory C] [SimplicialCategory D] {K : InfinityCosmos C} {L : InfinityCosmos D}
  {T : SSet.{u}}

/-- The actual comparison for extending a prescribed simplex boundary in a hom of a cosmos. -/
noncomputable abbrev boundaryExtensionMap (F : CosmologicalFunctor K L) (U V : C) (n : ℕ)
    (b : T ⟶ extensionCore (∂Δ[n] : SSet.{u}) (sHom U V)) :
    prescribedExtensions (boundary n).ι b ⟶
      prescribedExtensions (boundary n).ι (b ≫ extensionCorePostcomp _ (F.enriched.map U V)) :=
  prescribedExtensionMap (boundary n).ι (F.enriched.map U V) b

/-- Local categorical equivalence at `U,V` suffices for comparison of prescribed boundary
extensions in their simplicial hom, in every dimension. -/
theorem hasSimplicialHomotopyInverse_boundaryExtensionMap [T.KanComplex]
    (F : CosmologicalFunctor K L) (U V : C) (n : ℕ)
    (b : T ⟶ extensionCore (∂Δ[n] : SSet.{u}) (sHom U V))
    (hm : categoricalEquivalences (F.enriched.map U V)) :
    HasSimplicialHomotopyInverse (F.boundaryExtensionMap U V n b) := by
  let : Quasicategory (sHom U V) := K.functorSpaceQuasicategory U V
  let : Quasicategory (sHom (F.enriched.obj U) (F.enriched.obj V)) :=
    L.functorSpaceQuasicategory _ _
  exact hasSimplicialHomotopyInverse_prescribedExtensionMap (boundary n).ι (F.enriched.map U V) b hm

end LeanFormalizations.CosmologicalFunctor
