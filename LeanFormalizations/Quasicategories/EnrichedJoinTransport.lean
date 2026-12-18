module

public import LeanFormalizations.Quasicategories.SimplicialNerveJoin
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Change of enrichment for joins

A lax monoidal functor preserves the two full blocks of a join. For the
mixed homs it suffices to check terminality in the forward direction and
initiality in the backward direction after applying the functor. With
target simplicial sets this gives the nerve comparison used for
topological categories in HTT §1.2.8, p. 41.

The five declarations beginning with `enrichedFunctorTransport` adapt
[EnrichedFunctorTransport.lean](https://github.com/unaoya/SerrePositivity/blob/d5ba1dd6c7b8fe902324105c69cf61dc4124e6ac/SerrePositivity/KST/SConstruction/EnrichedFunctorTransport.lean)
from SerrePositivity. Copyright (c) 2026 Naoya Umezaki. Licensed under the
Apache License, Version 2.0, included in `LICENSES/SerrePositivity-Apache-2.0.txt`.
Changes here include the namespace, imports, documentation and section layout.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Limits

universe v v' u u' w w' w'' t

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {W : Type u'} [Category.{v'} W] [MonoidalCategory W]

section Functors

variable (F : V ⥤ W) [F.LaxMonoidal]
  {C : Type w} {D : Type w'} [EnrichedCategory V C] [EnrichedCategory V D]

/-- Transport an enriched functor along a lax monoidal functor. -/
@[expose] def enrichedFunctorTransport (E : EnrichedFunctor V C D) :
    EnrichedFunctor W (TransportEnrichment F C) (TransportEnrichment F D) where
  obj := E.obj
  map x y := F.map (E.map x y)
  map_id x := by
    change C at x
    change (Functor.LaxMonoidal.ε F ≫ F.map (eId (C := C) V x)) ≫ F.map (E.map x x) =
      Functor.LaxMonoidal.ε F ≫ F.map (eId (C := D) V (E.obj x))
    rw [Category.assoc, ← F.map_comp, E.map_id]
  map_comp x y z := by
    change C at x y z
    change (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp (C := C) V x y z)) ≫
        F.map (E.map x z) =
      (F.map (E.map x y) ⊗ₘ F.map (E.map y z)) ≫
        Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp (C := D) V (E.obj x) (E.obj y) (E.obj z))
    rw [Category.assoc, ← F.map_comp, E.map_comp, F.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_assoc]

/-- Transport keeps the object map. -/
lemma enrichedFunctorTransport_obj (E : EnrichedFunctor V C D) (x : TransportEnrichment F C) :
    (enrichedFunctorTransport F E).obj x = E.obj x := rfl

/-- The transported hom map is obtained by applying the base functor. -/
lemma enrichedFunctorTransport_map (E : EnrichedFunctor V C D)
    (x y : TransportEnrichment F C) :
    (enrichedFunctorTransport F E).map x y = F.map (E.map x y) := rfl

/-- Transport preserves identity functors. -/
lemma enrichedFunctorTransport_id :
    enrichedFunctorTransport F (EnrichedFunctor.id V C) =
      EnrichedFunctor.id W (TransportEnrichment F C) := by
  refine EnrichedFunctor.ext W
    (F := enrichedFunctorTransport F (EnrichedFunctor.id V C))
    (G := EnrichedFunctor.id W (TransportEnrichment F C)) (fun _ => rfl) ?_
  intro x y
  exact (Category.comp_id _).trans (F.map_id _)

/-- Transport preserves composition of enriched functors. -/
lemma enrichedFunctorTransport_comp {B : Type*} [EnrichedCategory V B]
    (E : EnrichedFunctor V C D) (G : EnrichedFunctor V D B) :
    enrichedFunctorTransport F (EnrichedFunctor.comp V E G) =
      EnrichedFunctor.comp W (enrichedFunctorTransport F E) (enrichedFunctorTransport F G) := by
  refine EnrichedFunctor.ext W
    (F := enrichedFunctorTransport F (EnrichedFunctor.comp V E G))
    (G := EnrichedFunctor.comp W (enrichedFunctorTransport F E)
      (enrichedFunctorTransport F G)) (fun _ => rfl) ?_
  intro x y
  exact (Category.comp_id _).trans (F.map_comp _ _)

end Functors

section FullyFaithful

variable (F : V ⥤ W) [F.Monoidal] (hF : F.FullyFaithful)
  {C : Type w} {D : Type w'} [EnrichedCategory V C] [EnrichedCategory V D]

/-- Transport along a fully faithful strong monoidal functor induces an
equivalence on enriched functors. Its inverse preserves the object map
and takes the unique preimage of each hom map.

For the simplicial universe lift, this recovers the enriched functors
between lifted enrichments when comparing the two simplicial nerves. -/
@[expose]
def enrichedFunctorTransportEquiv :
    EnrichedFunctor V C D ≃
      EnrichedFunctor W (TransportEnrichment F C) (TransportEnrichment F D) where
  toFun := enrichedFunctorTransport F
  invFun G :=
    { obj := G.obj
      map x y := hF.preimage (G.map x y)
      map_id x := by
        apply hF.map_injective
        apply (cancel_epi (Functor.LaxMonoidal.ε F)).1
        have h := G.map_id (show TransportEnrichment F C from x)
        change (Functor.LaxMonoidal.ε F ≫ F.map (eId V x)) ≫ G.map x x =
          Functor.LaxMonoidal.ε F ≫ F.map (eId (C := D) V (G.obj x)) at h
        simpa only [Category.assoc, F.map_comp, hF.map_preimage] using h
      map_comp x y z := by
        apply hF.map_injective
        apply (cancel_epi (Functor.LaxMonoidal.μ F (x ⟶[V] y) (y ⟶[V] z))).1
        have h := G.map_comp (show TransportEnrichment F C from x) y z
        change (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp V x y z)) ≫ G.map x z =
          (G.map x y ⊗ₘ G.map y z) ≫ Functor.LaxMonoidal.μ F _ _ ≫
            F.map (eComp (C := D) V (G.obj x) (G.obj y) (G.obj z)) at h
        simp only [F.map_comp, hF.map_preimage]
        rw [← Functor.LaxMonoidal.μ_natural_assoc, hF.map_preimage, hF.map_preimage]
        simpa only [Category.assoc] using h }
  left_inv G := by
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (hF.preimage_map (G.map x y))
  right_inv G := by
    refine EnrichedFunctor.ext W (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (hF.map_preimage (G.map x y))

@[simp]
theorem enrichedFunctorTransportEquiv_symm_obj
    (G : EnrichedFunctor W (TransportEnrichment F C) (TransportEnrichment F D)) (x : C) :
    ((enrichedFunctorTransportEquiv F hF).symm G).obj x = G.obj x := rfl

@[simp]
theorem enrichedFunctorTransportEquiv_symm_map
    (G : EnrichedFunctor W (TransportEnrichment F C) (TransportEnrichment F D)) (x y : C) :
    ((enrichedFunctorTransportEquiv F hF).symm G).map x y = hF.preimage (G.map x y) := rfl

end FullyFaithful

namespace EnrichedJoinPresentation

variable {C : Type w} {D : Type w'} {E : Type w''}
  [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]
  {i : EnrichedFunctor V C E} {j : EnrichedFunctor V D E}
  (P : EnrichedJoinPresentation V i j) (T : V ⥤ W) [T.LaxMonoidal]

/-- Transport a join when the images of its mixed homs remain terminal
and initial in the respective directions. -/
def transport
    (forward : ∀ c d, IsTerminal (T.obj (i.obj c ⟶[V] j.obj d)))
    (backward : ∀ d c, IsInitial (T.obj (j.obj d ⟶[V] i.obj c))) :
    EnrichedJoinPresentation W (enrichedFunctorTransport T i) (enrichedFunctorTransport T j) where
  objects := P.objects
  left x y := by
    have := P.left x y
    exact inferInstanceAs (IsIso (T.map (i.map x y)))
  right x y := by
    have := P.right x y
    exact inferInstanceAs (IsIso (T.map (j.map x y)))
  forward := forward
  backward := backward

/-- A lax monoidal functor preserving terminal and initial objects
transports every join presentation. -/
def transportOfPreserves [PreservesLimit (Functor.empty.{0} V) T]
    [PreservesColimit (Functor.empty.{0} V) T] :
    EnrichedJoinPresentation W (enrichedFunctorTransport T i) (enrichedFunctorTransport T j) :=
  P.transport T (fun c d ↦ (P.forward c d).isTerminalObj T _)
    (fun d c ↦ (P.backward d c).isInitialObj T _)

end EnrichedJoinPresentation

variable {C D E : Type w}
  [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]
  {i : EnrichedFunctor V C E} {j : EnrichedFunctor V D E}

/-- The simplicial nerve of a transported join is the join of the two
transported nerves. The two inclusions characterize the isomorphism. -/
theorem existsUnique_transportedSimplicialNerveJoinIso
    (P : EnrichedJoinPresentation V i j) (T : V ⥤ SSet.{t}) [T.LaxMonoidal]
    (forward : ∀ c d, IsTerminal (T.obj (i.obj c ⟶[V] j.obj d)))
    (backward : ∀ d c, IsInitial (T.obj (j.obj d ⟶[V] i.obj c))) :
    ∃! e : SimplicialNerve (ForgetEnrichment SSet.{t} (TransportEnrichment T E)) ≅
      simplicialJoin (SimplicialNerve (ForgetEnrichment SSet.{t} (TransportEnrichment T C)))
        (SimplicialNerve (ForgetEnrichment SSet.{t} (TransportEnrichment T D))),
      simplicialJoinInl _ _ ≫ e.inv = SimplicialNerve.map
        (C := ForgetEnrichment SSet.{t} (TransportEnrichment T C))
        (D := ForgetEnrichment SSet.{t} (TransportEnrichment T E)) (enrichedFunctorTransport T i) ∧
      simplicialJoinInr _ _ ≫ e.inv = SimplicialNerve.map
        (C := ForgetEnrichment SSet.{t} (TransportEnrichment T D))
        (D := ForgetEnrichment SSet.{t} (TransportEnrichment T E)) (enrichedFunctorTransport T j) :=
  existsUnique_simplicialNerveJoinIso
    (C := ForgetEnrichment SSet.{t} (TransportEnrichment T C))
    (D := ForgetEnrichment SSet.{t} (TransportEnrichment T D))
    (E := ForgetEnrichment SSet.{t} (TransportEnrichment T E))
    (i := enrichedFunctorTransport T i) (j := enrichedFunctorTransport T j)
    (P.transport T forward backward)

end

end LeanFormalizations.Quasicategories
