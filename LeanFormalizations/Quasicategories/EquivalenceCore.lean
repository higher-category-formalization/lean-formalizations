module

public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The simplicial subcomplex of invertible edges

A simplex belongs to the equivalence core if each of its one-dimensional
restrictions admits a backward edge and both inverse triangles. This
definition and its functoriality make sense for any simplicial set.

The core subcomplex and induced map follow Brendan Murphy's
[Apache-2.0 atoms-formal construction](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Isofibration.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
Here membership uses explicit inverse triangles.
-/

@[expose] public section

open CategoryTheory Functor Opposite
open scoped Simplicial

universe u

namespace SSet

/-- The subcomplex whose simplices have a two-sided inverse for every edge. -/
def equivalenceCore (X : SSet.{u}) : X.Subcomplex where
  obj n := { σ | ∀ θ : ⦋1⦌ ⟶ n.unop, Nonempty (Edge.mk' (X.map θ.op σ)).InvStruct }
  map f _ hσ θ := by
    have h := hσ (θ ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h

private theorem equivalenceCore_range {X Y : SSet.{u}} (f : X ⟶ Y) :
    Subcomplex.range ((equivalenceCore X).ι ≫ f) ≤ equivalenceCore Y := by
  rintro n _ ⟨⟨σ, hσ⟩, rfl⟩ θ
  obtain ⟨e⟩ := hσ θ
  refine ⟨(e.map f).ofEq ?_⟩
  exact NatTrans.naturality_apply f θ.op σ

/-- Restrict a simplicial map to the equivalence cores. -/
def equivalenceCoreMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    (equivalenceCore X : SSet.{u}) ⟶ (equivalenceCore Y : SSet.{u}) :=
  Subcomplex.lift ((equivalenceCore X).ι ≫ f) (by exact equivalenceCore_range f)

/-- The restricted map commutes with the core inclusions. -/
@[reassoc]
theorem equivalenceCoreMap_ι {X Y : SSet.{u}} (f : X ⟶ Y) :
    equivalenceCoreMap f ≫ (equivalenceCore Y).ι = (equivalenceCore X).ι ≫ f :=
  Subcomplex.lift_ι _ _

/-- A simplicial map carries two-sided inverse data to two-sided inverse data. -/
def equivalenceCoreFunctor : SSet.{u} ⥤ SSet.{u} where
  obj X := equivalenceCore X
  map := equivalenceCoreMap
  map_id X := by
    apply (cancel_mono (equivalenceCore X).ι).1
    rw [equivalenceCoreMap_ι, Category.comp_id, Category.id_comp]
  map_comp {X Y Z} f g := by
    apply (cancel_mono (equivalenceCore Z).ι).1
    simp only [equivalenceCoreMap_ι, Category.assoc, equivalenceCoreMap_ι_assoc]

/-- The core inclusions form a natural transformation to the identity. -/
def equivalenceCoreInclusion : equivalenceCoreFunctor.{u} ⟶ 𝟭 SSet.{u} where
  app X := (equivalenceCore X).ι
  naturality _ _ f := by
    rw [Functor.id_map]
    exact equivalenceCoreMap_ι f

-- The walking arrow's nondegenerate edge has no inverse in its nerve.
example {x y : Fin 2} (h : x < y) :
    (nerve.edgeMk (homOfLE h.le)).edge ∉ (equivalenceCore (nerve (Fin 2))).obj (op ⦋1⦌) := by
  intro hcore
  obtain ⟨I⟩ := hcore (𝟙 ⦋1⦌)
  let inverse : (nerve.edgeMk (homOfLE h.le)).InvStruct := I.ofEq rfl
  let f := inverse.inv
  exact (not_le_of_gt h) (leOfHom (nerve.homEquiv f))

end SSet
