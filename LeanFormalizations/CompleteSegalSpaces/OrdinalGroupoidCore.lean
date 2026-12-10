module

public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidAdjunction
public import LeanFormalizations.Quasicategories.EquivalenceCore

/-!
# Ordinal-groupoid singularization and the equivalence core

Every edge of the nerve of an ordinal groupoid has a two-sided inverse.
Consequently, all maps from the vertical weights of Riehl–Verity E.2.2(ii)
land in the equivalence core of their target. This yields an isomorphism
after singularization, natural in the target.

For the general range-to-core construction, see Brendan Murphy's
[Apache-2.0 atoms-formal formalization](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Isofibration.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
The ordinal-groupoid argument here uses explicit inverse triangles.
-/

@[expose] public section

open CategoryTheory Functor Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

open SSet

private theorem nonempty_invStruct_codiscrete {V : Type u} {x y : (nerve (Codiscrete V)) _⦋0⦌}
    (e : (nerve (Codiscrete V)).Edge x y) : Nonempty e.InvStruct := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  let g := (Codiscrete.iso y x).hom
  refine ⟨⟨nerve.edgeMk g, ?_, ?_⟩⟩
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff f g (𝟙 x)).2 (Subsingleton.elim _ _)).some
  · rw [← nerve.edgeMk_id]
    exact ((nerve.nonempty_compStruct_iff g f (𝟙 y)).2 (Subsingleton.elim _ _)).some

/-- Every map from an ordinal-groupoid nerve weight lands in the core. -/
theorem ordinalGroupoidNerve_range_le_equivalenceCore {X : SSet.{u}} {n : SimplexCategory}
    (f : ordinalGroupoidNerve.obj n ⟶ X) :
    Subcomplex.range f ≤ equivalenceCore X := by
  rintro d _ ⟨σ, rfl⟩ θ
  obtain ⟨e⟩ := nonempty_invStruct_codiscrete (Edge.mk' ((ordinalGroupoidNerve.obj n).map θ.op σ))
  refine ⟨(e.map f).ofEq ?_⟩
  exact NatTrans.naturality_apply f θ.op σ

/-- Vertical singularization inverts the inclusion of the equivalence core. -/
noncomputable def equivalenceCoreSingularIso :
    equivalenceCoreFunctor.{u} ⋙ ordinalGroupoidSingular ≅ ordinalGroupoidSingular := by
  let η := whiskerRight equivalenceCoreInclusion ordinalGroupoidSingular
  let : IsIso η := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro X
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro n
    apply (CategoryTheory.isIso_iff_bijective _).2
    constructor
    · intro a b h
      exact (cancel_mono (equivalenceCore X).ι).1 h
    · intro g
      exact ⟨Subcomplex.lift g (ordinalGroupoidNerve_range_le_equivalenceCore g),
        Subcomplex.lift_ι _ _⟩
  exact asIso η

/-- The comparison sends each simplex to its composite with the core inclusion. -/
theorem equivalenceCoreSingularIso_hom :
    (equivalenceCoreSingularIso.{u}).hom =
      whiskerRight equivalenceCoreInclusion ordinalGroupoidSingular := rfl

-- In particular the two-dimensional ordinal groupoid retains every reverse edge.
example (e : (ordinalGroupoidNerve.obj ⦋2⦌ : SSet.{0}) _⦋1⦌) :
    e ∈ (equivalenceCore (ordinalGroupoidNerve.obj ⦋2⦌)).obj (op ⦋1⦌) := by
  exact ordinalGroupoidNerve_range_le_equivalenceCore (𝟙 _) (op ⦋1⦌)
    (show e ∈ (Subcomplex.range (𝟙 (ordinalGroupoidNerve.obj ⦋2⦌ : SSet.{0}))).obj _
      from ⟨e, rfl⟩)

end LeanFormalizations.CompleteSegalSpaces
