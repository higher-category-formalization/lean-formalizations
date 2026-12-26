module

public import LeanFormalizations.InfinityCosmos.GenericArrow
public import LeanFormalizations.InfinityCosmos.CoherentEndpointPair
public import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryRepresentables

/-!
# Representatives of two-cells by intervals and coherent intervals

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 1.4.3.
The representations retain the actual parameter maps, their ordered endpoints,
the chosen cotensor transposes, and the homotopy relation on the distinguished
forward edges.
-/

@[expose] public section

open CategoryTheory Opposite SimplicialCategory SSet
open scoped Simplicial Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory.Representatives

open Quasicategories
open Quasicategories.ArrowHomotopyComparison (intervalEdge)
open SSet.HomotopyCategory (homMk)

noncomputable section

/-- Equality in the ordinary homotopy category is precisely left homotopy of
the given parallel edges, not merely existence of another representative. -/
theorem homMk_eq_iff_homotopicL {Q : SSet.{v}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (e d : Q.Edge x y) :
    homMk e = homMk d ↔ Truncated.HomotopicL e.toTruncated d.toTruncated := by
  have mapEdge (a : Q.Edge x y) :
      (toEdgeHomotopyCategory Q).map (homMk a) =
        Truncated.HomotopyCategory₂.homMk a.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _
      (fun z ↦ Truncated.HomotopyCategory₂.homMk_id (.mk z))
      (fun t ↦ t.homotopyCategory₂_fac) a.toTruncated
  constructor
  · intro h
    have h' := congrArg (fun z ↦ (toEdgeHomotopyCategory Q).map z) h
    rw [mapEdge, mapEdge] at h'
    exact Quotient.exact h'
  · rintro ⟨h⟩
    have h' := Truncated.HomotopyCategory.homMk_comp_homMk h
    rw [Truncated.HomotopyCategory.homMk_id, Category.comp_id] at h'
    exact h'

/-- The same equality is equivalently right homotopy. -/
theorem homMk_eq_iff_homotopicR {Q : SSet.{v}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (e d : Q.Edge x y) :
    homMk e = homMk d ↔ Truncated.HomotopicR e.toTruncated d.toTruncated :=
  (homMk_eq_iff_homotopicL e d).trans Truncated.homotopicL_iff_homotopicR

private theorem intervalEdgeMap_yoneda {Q : SSet.{v}} (h : (Δ[1] : SSet.{v}) ⟶ Q) :
    (intervalEdge.map h).edge = SSet.yonedaEquiv h := by
  change h.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v}))) = _
  rw [← SSet.yonedaEquiv_comp, Category.id_comp]

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X A : C}

/-- Parameter maps from the standard interval with the given ordered endpoints. -/
abbrev IntervalRepresentative (f g : X ⟶ A) :=
  {h : (Δ[1] : SSet.{v}) ⟶ sHom X A //
    h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = homEquiv' X A f ∧
    h.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = homEquiv' X A g}

namespace IntervalRepresentative

variable {f g : X ⟶ A}

/-- The actual forward edge of the supplied parameter map. -/
def edge (r : IntervalRepresentative f g) :
    (sHom X A).Edge (homEquiv' X A f) (homEquiv' X A g) :=
  (intervalEdge.map r.1).ofEq r.2.1 r.2.2

/-- The two-cell represented by this actual forward edge. -/
def twoCell (r : IntervalRepresentative f g) : ofHom f ⟶ ofHom g :=
  twoCellEquiv.symm (homMk r.edge)

/-- The simplicial Yoneda inverse of a supplied edge has the same ordered endpoints. -/
def fromEdge (e : (sHom X A).Edge (homEquiv' X A f) (homEquiv' X A g)) :
    IntervalRepresentative f g := by
  let h := SSet.yonedaEquiv.symm e.edge
  have he : (intervalEdge.map h).edge = e.edge := by
    calc
      _ = SSet.yonedaEquiv h := by
        change h.app _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v}))) = _
        rw [← SSet.yonedaEquiv_comp, Category.id_comp]
      _ = _ := Equiv.apply_symm_apply _ _
  exact ⟨h, (intervalEdge.map h).src_eq.symm.trans
      ((congrArg ((sHom X A).δ 1) he).trans e.src_eq),
    (intervalEdge.map h).tgt_eq.symm.trans
      ((congrArg ((sHom X A).δ 0) he).trans e.tgt_eq)⟩

/-- Reconstruction recovers the given edge, including its exact endpoints. -/
theorem fromEdge_edge (e : (sHom X A).Edge (homEquiv' X A f) (homEquiv' X A g)) :
    (fromEdge e).edge = e := by
  apply Edge.ext
  change (intervalEdge.map (SSet.yonedaEquiv.symm e.edge)).edge = e.edge
  exact (intervalEdgeMap_yoneda _).trans (Equiv.apply_symm_apply _ _)

/-- The represented cells coincide exactly for homotopic parameter edges. -/
theorem twoCell_eq_iff_homotopicL (K : InfinityCosmos C) (r s : IntervalRepresentative f g) :
    r.twoCell = s.twoCell ↔ Truncated.HomotopicL r.edge.toTruncated s.edge.toTruncated := by
  let : (sHom X A).Quasicategory := K.functorSpaceQuasicategory X A
  constructor
  · intro h
    exact (homMk_eq_iff_homotopicL r.edge s.edge).1 (twoCellEquiv.symm.injective h)
  · intro h
    exact congrArg (fun a ↦ (twoCellEquiv.symm a : ofHom f ⟶ ofHom g))
      ((homMk_eq_iff_homotopicL r.edge s.edge).2 h)

/-- Equivalently, the parameter edges are right homotopic. -/
theorem twoCell_eq_iff_homotopicR (K : InfinityCosmos C) (r s : IntervalRepresentative f g) :
    r.twoCell = s.twoCell ↔ Truncated.HomotopicR r.edge.toTruncated s.edge.toTruncated := by
  let : (sHom X A).Quasicategory := K.functorSpaceQuasicategory X A
  exact (twoCell_eq_iff_homotopicL K r s).trans Truncated.homotopicL_iff_homotopicR

end IntervalRepresentative

/-- Every supplied two-cell admits an actual interval representative. -/
theorem exists_intervalRepresentative (K : InfinityCosmos C) {f g : X ⟶ A}
    (α : ofHom f ⟶ ofHom g) :
    ∃ r : IntervalRepresentative f g, r.twoCell = α := by
  let : (sHom X A).Quasicategory := K.functorSpaceQuasicategory X A
  obtain ⟨e, he⟩ := HomotopyTwoCategory.exists_edge α
  refine ⟨IntervalRepresentative.fromEdge e, ?_⟩
  change twoCellEquiv.symm (homMk (IntervalRepresentative.fromEdge e).edge) = α
  rw [IntervalRepresentative.fromEdge_edge, he, Equiv.symm_apply_apply]

/-- Maps into the given interval cotensor with the actual endpoint composites. -/
abbrev IntervalCotensorRepresentative (T : SimplicialCotensor (Δ[1] : SSet.{v}) A)
    (f g : X ⟶ A) :=
  {t : X ⟶ T.obj // t ≫ T.intervalEndpoint 0 = f ∧ t ≫ T.intervalEndpoint 1 = g}

/-- The cotensor universal property restricts to exactly the stated boundaries. -/
def intervalCotensorEquiv (T : SimplicialCotensor (Δ[1] : SSet.{v}) A) (f g : X ⟶ A) :
    IntervalCotensorRepresentative T f g ≃ IntervalRepresentative f g := by
  refine (T.homEquiv X).subtypeEquiv ?_
  intro t
  change (t ≫ T.intervalEndpoint 0 = f ∧ t ≫ T.intervalEndpoint 1 = g) ↔
    ((T.homEquiv X t).app _ (stdSimplex.obj₀Equiv.symm 0) = homEquiv' X A f ∧
      (T.homEquiv X t).app _ (stdSimplex.obj₀Equiv.symm 1) = homEquiv' X A g)
  rw [T.homEquiv_app_interval_vertex t 0, T.homEquiv_app_interval_vertex t 1]
  exact ⟨fun h ↦ ⟨congrArg (homEquiv' X A) h.1, congrArg (homEquiv' X A) h.2⟩,
    fun h ↦ ⟨(homEquiv' X A).injective h.1, (homEquiv' X A).injective h.2⟩⟩

/-- The parameter map of the cotensor representative is its actual transpose. -/
theorem intervalCotensorEquiv_family (T : SimplicialCotensor (Δ[1] : SSet.{v}) A)
    {f g : X ⟶ A} (t : IntervalCotensorRepresentative T f g) :
    (intervalCotensorEquiv T f g t).1 = T.homEquiv X t.1 := rfl

/-- In particular every two-cell has the specified-endpoint functor into the chosen cotensor. -/
theorem exists_intervalCotensorRepresentative (K : InfinityCosmos C) {f g : X ⟶ A}
    (α : ofHom f ⟶ ofHom g) :
    ∃ t : IntervalCotensorRepresentative (K.cotensor Δ[1] A) f g,
      (intervalCotensorEquiv (K.cotensor Δ[1] A) f g t).twoCell = α := by
  obtain ⟨r, hr⟩ := exists_intervalRepresentative K α
  let E := intervalCotensorEquiv (K.cotensor Δ[1] A) f g
  exact ⟨E.symm r, (congrArg IntervalRepresentative.twoCell (E.apply_symm_apply r)).trans hr⟩

/-- The actual distinguished forward interval in the walking coherent isomorphism. -/
def coherentForwardInterval : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge

private theorem coherentForwardInterval_edge :
    coherentForwardInterval.{v}.app _ intervalEdge.edge = coherentIso.hom.edge :=
  (intervalEdgeMap_yoneda coherentForwardInterval).trans (Equiv.apply_symm_apply _ _)

theorem coherentForwardInterval_zero :
    coherentForwardInterval.{v}.app _ (stdSimplex.obj₀Equiv.symm 0) = coherentIso.x₀ :=
  (intervalEdge.map coherentForwardInterval).src_eq.symm.trans
    ((congrArg (coherentIso.{v}.δ 1) coherentForwardInterval_edge).trans coherentIso.hom.src_eq)

theorem coherentForwardInterval_one :
    coherentForwardInterval.{v}.app _ (stdSimplex.obj₀Equiv.symm 1) = coherentIso.x₁ :=
  (intervalEdge.map coherentForwardInterval).tgt_eq.symm.trans
    ((congrArg (coherentIso.{v}.δ 0) coherentForwardInterval_edge).trans coherentIso.hom.tgt_eq)

/-- Coherent parameter maps with the given source and target. -/
abbrev CoherentRepresentative (f g : X ⟶ A) :=
  {h : coherentIso.{v} ⟶ sHom X A //
    h.app (op ⦋0⦌) coherentIso.x₀ = homEquiv' X A f ∧
    h.app (op ⦋0⦌) coherentIso.x₁ = homEquiv' X A g}

namespace CoherentRepresentative

variable {f g : X ⟶ A}

/-- Restrict the supplied map along the literal distinguished forward interval. -/
def restriction (r : CoherentRepresentative f g) : IntervalRepresentative f g :=
  ⟨coherentForwardInterval ≫ r.1,
    (congrArg (r.1.app (op ⦋0⦌)) coherentForwardInterval_zero).trans r.2.1,
    (congrArg (r.1.app (op ⦋0⦌)) coherentForwardInterval_one).trans r.2.2⟩

/-- The underlying edge of the restriction is the image of the distinguished coherent edge. -/
theorem restriction_edge (r : CoherentRepresentative f g) :
    r.restriction.edge.edge = (coherentIso.hom.map r.1).edge := by
  change r.1.app _ (coherentForwardInterval.app _ intervalEdge.edge) =
    r.1.app _ coherentIso.hom.edge
  exact congrArg (r.1.app (op ⦋1⦌)) coherentForwardInterval_edge

/-- The coherent representative yields the two-cell of its forward restriction. -/
def twoCell (r : CoherentRepresentative f g) : ofHom f ⟶ ofHom g :=
  r.restriction.twoCell

/-- The two-cell represented by any coherent parameter map is invertible. -/
theorem isIso_twoCell (K : InfinityCosmos C) (r : CoherentRepresentative f g) :
    IsIso r.twoCell := by
  let : (sHom X A).Quasicategory := K.functorSpaceQuasicategory X A
  have hInv : Nonempty r.restriction.edge.InvStruct :=
    ⟨(coherentIso.invStructHom.map r.1).ofEq (restriction_edge r).symm⟩
  obtain ⟨I⟩ := hInv
  let e : SSet.HomotopyCategory.mk (homEquiv' X A f) ≅
      SSet.HomotopyCategory.mk (homEquiv' X A g) :=
    { hom := homMk r.restriction.edge
      inv := homMk I.inv
      hom_inv_id := (SSet.HomotopyCategory.homMk_comp_homMk I.homInvId).trans
        (SSet.HomotopyCategory.homMk_id _)
      inv_hom_id := (SSet.HomotopyCategory.homMk_comp_homMk I.invHomId).trans
        (SSet.HomotopyCategory.homMk_id _) }
  have hIso : IsIso (homMk r.restriction.edge) := e.isIso_hom
  let F := homFunctor X A
  have : IsIso (F.map r.twoCell) := by
    change IsIso (twoCellEquiv (twoCellEquiv.symm (homMk r.restriction.edge)))
    rw [Equiv.apply_symm_apply]
    exact hIso
  exact isIso_of_reflects_iso r.twoCell F

/-- Equality of coherent representatives means homotopy of their common forward restrictions. -/
theorem twoCell_eq_iff_homotopicL (K : InfinityCosmos C) (r s : CoherentRepresentative f g) :
    r.twoCell = s.twoCell ↔
      Truncated.HomotopicL r.restriction.edge.toTruncated s.restriction.edge.toTruncated :=
  IntervalRepresentative.twoCell_eq_iff_homotopicL K r.restriction s.restriction

/-- The equivalent right homotopy condition on the same actual restrictions. -/
theorem twoCell_eq_iff_homotopicR (K : InfinityCosmos C) (r s : CoherentRepresentative f g) :
    r.twoCell = s.twoCell ↔
      Truncated.HomotopicR r.restriction.edge.toTruncated s.restriction.edge.toTruncated :=
  IntervalRepresentative.twoCell_eq_iff_homotopicR K r.restriction s.restriction

end CoherentRepresentative

/-- Every specified invertible two-cell has a coherent parameter map with those endpoints. -/
theorem exists_coherentRepresentative (K : InfinityCosmos C) {f g : X ⟶ A}
    (α : ofHom f ≅ ofHom g) :
    ∃ r : CoherentRepresentative f g, r.twoCell = α.hom := by
  let : (sHom X A).Quasicategory := K.functorSpaceQuasicategory X A
  obtain ⟨h, h₀, h₁, he⟩ := exists_coherentIso_representing_iso ((homFunctor X A).mapIso α)
  let r : CoherentRepresentative f g := ⟨h, h₀, h₁⟩
  have he' : r.restriction.edge = (coherentIso.hom.map h).ofEq h₀ h₁ :=
    Edge.ext (CoherentRepresentative.restriction_edge r)
  refine ⟨r, ?_⟩
  apply twoCellEquiv.injective
  change twoCellEquiv (twoCellEquiv.symm (homMk r.restriction.edge)) = twoCellEquiv α.hom
  rw [Equiv.apply_symm_apply, he']
  exact he

/-- Maps into the chosen coherent cotensor with the fixed endpoint composites. -/
abbrev CoherentCotensorRepresentative (K : InfinityCosmos C) (f g : X ⟶ A) :=
  {t : X ⟶ (K.cotensor coherentIso.{v} A).obj //
    t ≫ K.coherentSourceEvaluation A = f ∧ t ≫ K.coherentTargetEvaluation A = g}

/-- The coherent cotensor transpose is an equivalence preserving both actual evaluations. -/
def coherentCotensorEquiv (K : InfinityCosmos C) (f g : X ⟶ A) :
    CoherentCotensorRepresentative K f g ≃ CoherentRepresentative f g := by
  refine ((K.cotensor coherentIso.{v} A).homEquiv X).subtypeEquiv ?_
  intro t
  change (t ≫ K.coherentSourceEvaluation A = f ∧ t ≫ K.coherentTargetEvaluation A = g) ↔
    (((K.cotensor coherentIso.{v} A).homEquiv X t).app _ coherentIso.x₀ = homEquiv' X A f ∧
      ((K.cotensor coherentIso.{v} A).homEquiv X t).app _ coherentIso.x₁ = homEquiv' X A g)
  rw [K.coherentSourceEvaluation_homEquiv A t, K.coherentTargetEvaluation_homEquiv A t]
  exact ⟨fun h ↦ ⟨congrArg (homEquiv' X A) h.1, congrArg (homEquiv' X A) h.2⟩,
    fun h ↦ ⟨(homEquiv' X A).injective h.1, (homEquiv' X A).injective h.2⟩⟩

/-- The coherent cotensor family is the actual cotensor transpose. -/
theorem coherentCotensorEquiv_family (K : InfinityCosmos C) {f g : X ⟶ A}
    (t : CoherentCotensorRepresentative K f g) :
    (coherentCotensorEquiv K f g t).1 = (K.cotensor coherentIso.{v} A).homEquiv X t.1 := rfl

/-- Each supplied invertible two-cell admits its specified-endpoint coherent cotensor functor. -/
theorem exists_coherentCotensorRepresentative (K : InfinityCosmos C) {f g : X ⟶ A}
    (α : ofHom f ≅ ofHom g) :
    ∃ t : CoherentCotensorRepresentative K f g,
      (coherentCotensorEquiv K f g t).twoCell = α.hom := by
  obtain ⟨r, hr⟩ := exists_coherentRepresentative K α
  let E := coherentCotensorEquiv K f g
  exact ⟨E.symm r, (congrArg CoherentRepresentative.twoCell (E.apply_symm_apply r)).trans hr⟩

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory.Representatives
