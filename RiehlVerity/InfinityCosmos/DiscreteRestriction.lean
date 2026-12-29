module

public import RiehlVerity.InfinityCosmos.MappingSpace
public import RiehlVerity.InfinityCosmos.CotensorRestrictionEquivalence
public import RiehlVerity.InfinityCosmos.TrivialFibrationPullback
public import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions

import LeanFormalizations.Quasicategories.EquivalenceCoreKan
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Detecting discrete objects by restriction to the forward edge

Riehl–Verity, *Elements*, [Lemma 1.1.30][kan] and [Lemma 1.2.27][discrete].
The forward edge of the walking isomorphism is Kan–Quillen anodyne.
For a Kan target, restriction therefore lifts against all monomorphisms.
In reverse, a section extends each arrow to a coherent isomorphism.
Consequently every edge is invertible, so the quasicategory is Kan.

At each probe the two cotensor comparisons identify the represented
restriction with this same map of function spaces. The original map in
the cosmos is always an isofibration by monicity of the weight inclusion.

[kan]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=26
[discrete]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=40

Uses Mathlib's [closed adjunction][closed] by Kim Morrison, Bhavik Mehta,
Daniel Carranza and Joël Riou, [arrow isomorphisms][arrow] by Markus
Himmel, and [invariance of morphism properties][prop] by Andrew Yang,
under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

[closed]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L267-L270
[arrow]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L215-L224
[prop]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Basic.lean#L534-L539
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed MorphismProperty SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open Quasicategories

noncomputable section

/-- The actual arrow of the walking isomorphism, from its source to its target. -/
def coherentForwardEdge : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

/-- Elements 1.1.30. The restriction on function spaces is a trivial fibration
precisely for Kan quasicategories. -/
theorem kanComplex_iff_coherentRestriction (Q : SSet.{v}) [Q.Quasicategory] :
    Q.KanComplex ↔ (monomorphisms SSet.{v}).rlp ((pre coherentForwardEdge).app Q) := by
  constructor
  · intro h
    exact anodyneExtensions.rlp_pre anodyneExtensions_coherentIso_forwardEdge
  · intro h
    obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms h
    apply kanComplex_of_quasicategory_of_invStruct
    intro e
    let f := SSet.yonedaEquiv.symm e
    have hf : ∃ g : coherentIso.{v} ⟶ Q, coherentForwardEdge ≫ g = f := by
      refine ⟨uncurry' (curry' f ≫ s), ?_⟩
      unfold uncurry'
      rw [← Category.assoc, rightUnitor_inv_naturality, Category.assoc,
        ← uncurry_pre_app, Category.assoc, hs, Category.comp_id, curry', uncurry_curry,
        Iso.inv_hom_id_assoc]
    have := (nonempty_invStruct_iff_exists_coherentIso_extension f).mpr hf
    have hy : SSet.yonedaEquiv f = e := SSet.yonedaEquiv.apply_symm_apply _
    rw [hy] at this
    exact this

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (E : C)

/-- Restriction of the chosen coherent interval cotensor to the chosen arrow cotensor. -/
def coherentRestriction :
    (K.cotensor coherentIso E).obj ⟶ (K.cotensor Δ[1] E).obj :=
  (K.cotensor coherentIso E).restrict (K.cotensor Δ[1] E) coherentForwardEdge

/-- Monicity of the inclusion supplies the isofibration for every object. -/
theorem isofibration_coherentRestriction :
    K.isofibrations (K.coherentRestriction E) := by
  let : Mono coherentForwardEdge.{v} := by
    rw [coherentForwardEdge, ← ordinalGroupoidOneIso_forwardEdge]
    let := CompleteSegalSpaces.mono_simplexToOrdinalGroupoid_app.{v} ⦋1⦌
    infer_instance
  exact K.isofibration_cotensor_restrict E coherentForwardEdge

/-- Elements 1.2.27. Detect discreteness by a single trivial fibration in the cosmos. -/
theorem isDiscrete_iff_trivialFibration_coherentRestriction :
    IsDiscrete E ↔ K.isofibrations (K.coherentRestriction E) ∧
      IsRepresentableEquivalence (K.coherentRestriction E) := by
  have probe (X : C) : (sHom X E).KanComplex ↔
      (monomorphisms SSet.{v}).rlp ((eCoyoneda SSet.{v} X).map (K.coherentRestriction E)) := by
    let T := K.cotensor coherentIso E
    let U := K.cotensor Δ[1] E
    let e : Arrow.mk ((eCoyoneda SSet.{v} X).map (K.coherentRestriction E)) ≅
        Arrow.mk ((pre coherentForwardEdge).app (sHom X E)) :=
      Arrow.isoMk (T.homIso X) (U.homIso X) (T.homIso_restrict U coherentForwardEdge X).symm
    let := K.functorSpaceQuasicategory X E
    rw [kanComplex_iff_coherentRestriction, (monomorphisms SSet.{v}).rlp.arrow_mk_iso_iff e]
  constructor
  · intro h
    exact ⟨K.isofibration_coherentRestriction E, fun X ↦
      categoricalEquivalence_of_rlp_monomorphisms ((probe X).mp (h X))⟩
  · rintro ⟨hp, he⟩ X
    exact (probe X).mpr (K.representable_rlp_monomorphisms_of_trivialFibration hp he X)

end

end LeanFormalizations.InfinityCosmos
