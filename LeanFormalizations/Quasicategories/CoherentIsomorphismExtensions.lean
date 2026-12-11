module

public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidStandardSimplex
public import Mathlib.AlgebraicTopology.Quasicategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.Logic.Equiv.Defs

/-!
# Extension to a coherent isomorphism

The degree-one ordinal-groupoid weight identifies its vertices with the two
objects of the walking isomorphism. Under this comparison the standard edge
is exactly the forward edge, so its inclusion is ordinary anodyne. An edge
with both inverse triangles lands in the equivalence core. Kan lifting there
gives its extension over the coherent interval. Conversely, a map from this
interval sends the canonical inverse edge and triangles to inverse data.

This proves Riehl–Verity Corollaries 1.1.16 and D.4.16 in the form of
Definition 1.1.13. For a proof using right anodyne extensions, see Brendan
Murphy's [Apache-2.0 atoms-formal Isofibration.lean](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/Isofibration.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet LeanFormalizations.CompleteSegalSpaces

/-- The ordinal-groupoid weight on vertices zero and one is the walking coherent isomorphism. -/
def ordinalGroupoidOneIso : ordinalGroupoidNerve.{u}.obj ⦋1⦌ ≅ coherentIso.{u} :=
  (Codiscrete.functorToCat ⋙ nerveFunctor).mapIso
    (Equiv.toIso (Equiv.ulift.trans (finTwoEquiv.trans Equiv.ulift.symm)))

/-- The degree-one comparison sends the standard edge to the forward edge of the walking
coherent isomorphism. -/
theorem ordinalGroupoidOneIso_forwardEdge :
    simplexToOrdinalGroupoid.{u}.app ⦋1⦌ ≫ ordinalGroupoidOneIso.{u}.hom =
      SSet.yonedaEquiv.symm coherentIso.hom.edge := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact CategoryTheory.Functor.ext (fun i ↦ by fin_cases i <;> rfl)
    (by intros; apply Subsingleton.elim)

/-- Including the forward edge of the walking coherent isomorphism is ordinary anodyne. -/
theorem anodyneExtensions_coherentIso_forwardEdge :
    anodyneExtensions (SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge :
      (Δ[1] : SSet.{u}) ⟶ coherentIso.{u}) := by
  let e : Arrow.mk (simplexToOrdinalGroupoid.{u}.app ⦋1⦌) ≅
      Arrow.mk (SSet.yonedaEquiv.symm coherentIso.hom.{u}.edge) :=
    Arrow.isoMk (Iso.refl _) ordinalGroupoidOneIso (by
      change (𝟙 (Δ[1] : SSet.{u})) ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge =
        simplexToOrdinalGroupoid.app ⦋1⦌ ≫ ordinalGroupoidOneIso.hom
      rw [Category.id_comp]
      exact ordinalGroupoidOneIso_forwardEdge.{u}.symm)
  exact (anodyneExtensions.arrow_mk_iso_iff e).1 (anodyneExtensions_simplexToOrdinalGroupoid 1)

/-- An edge in a quasicategory has a common inverse and both inverse triangles exactly when
it extends to the walking coherent isomorphism with the prescribed forward edge. -/
theorem nonempty_invStruct_iff_exists_coherentIso_extension
    {X : SSet.{u}} [X.Quasicategory] (f : (Δ[1] : SSet.{u}) ⟶ X) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv f)).InvStruct ↔
      ∃ g : coherentIso.{u} ⟶ X, SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ g = f := by
  constructor
  · intro hInv
    let C := equivalenceCore X
    have hMem : SSet.yonedaEquiv f ∈ C.obj _ := edge_mem_equivalenceCore_iff.mpr hInv
    let inCore : (Δ[1] : SSet.{u}) ⟶ (C : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv f, hMem⟩
    have hCore : inCore ≫ C.ι = f := by
      dsimp only [inCore]
      rw [SSet.yonedaEquiv_symm_comp]
      exact SSet.yonedaEquiv.symm_apply_apply _
    let edge : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
      SSet.yonedaEquiv.symm coherentIso.hom.edge
    let : (C : SSet.{u}).KanComplex := kanComplex_equivalenceCore X
    let : HasLiftingProperty edge (terminal.from (C : SSet.{u})) :=
      anodyneExtensions_coherentIso_forwardEdge _ (by
        rw [← HomotopicalAlgebra.fibration_iff]
        infer_instance)
    let sq : CommSq inCore edge (terminal.from (C : SSet.{u})) (terminal.from coherentIso) :=
      ⟨terminal.hom_ext _ _⟩
    refine ⟨sq.lift ≫ C.ι, ?_⟩
    change edge ≫ sq.lift ≫ C.ι = f
    rw [← Category.assoc, sq.fac_left, hCore]
  · rintro ⟨g, hg⟩
    have hEdge : (coherentIso.hom.map g).edge = SSet.yonedaEquiv f := by
      change g.app _ coherentIso.hom.edge = _
      rw [← Equiv.apply_symm_apply SSet.yonedaEquiv coherentIso.hom.edge, ← SSet.yonedaEquiv_comp, hg]
    exact ⟨(coherentIso.invStructHom.map g).ofEq hEdge⟩

-- A nonidentity edge extends with its forward direction fixed.
example :
    ∃ g : coherentIso.{u} ⟶ coherentIso.{u},
      SSet.yonedaEquiv.symm coherentIso.hom.edge ≫ g = SSet.yonedaEquiv.symm coherentIso.hom.edge := by
  apply (nonempty_invStruct_iff_exists_coherentIso_extension _).mp
  exact ⟨coherentIso.invStructHom.ofEq (Equiv.apply_symm_apply _ _).symm⟩

end LeanFormalizations.Quasicategories
