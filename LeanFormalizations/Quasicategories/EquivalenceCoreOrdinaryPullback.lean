module

public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Core

import LeanFormalizations.Quasicategories.EquivalenceCoreHomotopyFaithful
import LeanFormalizations.Quasicategories.EquivalenceCoreHomotopyImage
import Mathlib.CategoryTheory.IsoCat
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# The pullback description of the equivalence core

Cisinski, *Higher Categories and Homotopical Algebra*, §3.5.2.
The equivalence core of a quasicategory is the pullback of the nerve of
the core of its fundamental category along the nerve adjunction unit.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace SSet

open LeanFormalizations.Quasicategories

private abbrev ordinaryCore (X : SSet.{u}) : Cat.{u, u} :=
  Cat.of (Core X.HomotopyCategory)

private abbrev ordinaryCoreInclusion (X : SSet.{u}) :
    ordinaryCore X ⟶ hoFunctor.obj X := (Core.inclusion X.HomotopyCategory).toCatHom

private theorem ordinaryCoreInclusion_mono (X : SSet.{u}) :
    Mono (ordinaryCoreInclusion X) := by
  constructor
  intro C a b h
  have hh := congrArg Cat.Hom.toFunctor h
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun x => ?_) ?_
  · exact congrArg Core.mk (Functor.congr_obj hh x)
  · intro x y f
    apply (Core.inclusion X.HomotopyCategory).map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom hh f

private theorem mono_nerveMap_ordinaryCoreInclusion (X : SSet.{u}) :
    Mono (nerveMap (Core.inclusion X.HomotopyCategory)) := by
  let : Mono (ordinaryCoreInclusion X) := ordinaryCoreInclusion_mono X
  let := nerveAdjunction.rightAdjoint_preservesLimits
  change Mono (nerveFunctor.map (ordinaryCoreInclusion X))
  infer_instance

private theorem kanComplex_ordinaryCoreNerve (X : SSet.{u}) :
    (nerve (Core X.HomotopyCategory)).KanComplex := by
  let e := Cat.equivOfIso (nerveFunctorCompHoFunctorIso.app (ordinaryCore X))
  have h := @isGroupoid_of_reflects_iso _ _ _ _ e.functor
    e.fullyFaithfulFunctor.reflectsIsomorphisms (inferInstanceAs (IsGroupoid (Core X.HomotopyCategory)))
  exact (kanComplex_iff_quasicategory_and_isGroupoid _).2 ⟨inferInstance, h⟩

private theorem unit_reflects_inverse {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : Edge x y) (h : Nonempty (e.map (nerveAdjunction.unit.app X)).InvStruct) :
    Nonempty e.InvStruct := by
  let η := nerveAdjunction.unit.app X
  obtain ⟨I⟩ := h
  have hIso : IsIso (HomotopyCategory.homMk (e.map η)) :=
    ⟨⟨HomotopyCategory.homMk I.inv,
      (HomotopyCategory.homMk_comp_homMk I.homInvId).trans (HomotopyCategory.homMk_id _),
      (HomotopyCategory.homMk_comp_homMk I.invHomId).trans (HomotopyCategory.homMk_id _)⟩⟩
  rw [← mapHomotopyCategory_map_homMk] at hIso
  have : IsIso (hoFunctor.map η) := inferInstance
  let : (mapHomotopyCategory η).IsEquivalence := (Cat.equivOfIso (asIso (hoFunctor.map η))).isEquivalence_functor
  let : IsIso ((mapHomotopyCategory η).map (HomotopyCategory.homMk e)) := hIso
  have : IsIso (HomotopyCategory.homMk e) :=
    isIso_of_reflects_iso _ (mapHomotopyCategory η)
  let F := toEdgeHomotopyCategory X
  have hF : IsIso (F.map (HomotopyCategory.homMk e)) := inferInstance
  have hEdge : F.map (HomotopyCategory.homMk e) =
      Truncated.HomotopyCategory₂.homMk e.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _ _
      (fun t ↦ t.homotopyCategory₂_fac) e.toTruncated
  exact (edge_invStruct_iff_isIso₂ e).2 (hEdge ▸ hF)

private theorem mem_equivalenceCore_of_unit_image {X : SSet.{u}} [X.Quasicategory]
    {n : SimplexCategoryᵒᵖ} {s : X.obj n}
    (h : (nerveAdjunction.unit.app X).app n s ∈ (equivalenceCore (nerve X.HomotopyCategory)).obj n) :
    s ∈ (equivalenceCore X).obj n := by
  intro θ
  obtain ⟨I⟩ := h θ
  apply unit_reflects_inverse
  exact ⟨I.ofEq (NatTrans.naturality_apply (nerveAdjunction.unit.app X) θ.op s).symm⟩

private noncomputable def coreInclusionFunctorToOrdinaryCore (X : SSet.{u}) [X.Quasicategory] :
    hoFunctor.obj (equivalenceCore X : SSet.{u}) ⟶ ordinaryCore X :=
  let K := (equivalenceCore X : SSet.{u})
  let : IsGroupoid K.HomotopyCategory :=
    ((kanComplex_iff_quasicategory_and_isGroupoid K).1 (kanComplex_equivalenceCore X)).2
  let : Groupoid.{u} K.HomotopyCategory := Groupoid.ofIsGroupoid
  (Core.functorToCore (mapHomotopyCategory (equivalenceCore X).ι)).toCatHom

/-- The actual core inclusion has its adjoint transpose in the ordinary core of the
fundamental category. -/
noncomputable def equivalenceCoreToOrdinaryCoreNerve (X : SSet.{u}) [X.Quasicategory] :
    (equivalenceCore X : SSet.{u}) ⟶ nerve (Core X.HomotopyCategory) :=
  nerveAdjunction.homEquiv _ (ordinaryCore X) (coreInclusionFunctorToOrdinaryCore X)

/-- The two maps from the simplicial core to the nerve of the fundamental category agree. -/
theorem equivalenceCoreToOrdinaryCoreNerve_comm (X : SSet.{u}) [X.Quasicategory] :
    (equivalenceCore X).ι ≫ nerveAdjunction.unit.app X =
      equivalenceCoreToOrdinaryCoreNerve X ≫ nerveMap (Core.inclusion X.HomotopyCategory) := by
  change _ = nerveAdjunction.homEquiv _ (ordinaryCore X)
    (coreInclusionFunctorToOrdinaryCore X) ≫ nerveFunctor.map (ordinaryCoreInclusion X)
  rw [← nerveAdjunction.homEquiv_naturality_right]
  have h : coreInclusionFunctorToOrdinaryCore X ≫ ordinaryCoreInclusion X =
      hoFunctor.map (equivalenceCore X).ι := rfl
  rw [h, nerveAdjunction.homEquiv_unit]
  exact nerveAdjunction.unit.naturality (equivalenceCore X).ι

/-- Cisinski §3.5.2. The simplicial equivalence core with its original inclusion
is the pullback of the nerve of the ordinary core along the adjunction unit. -/
theorem isPullback_equivalenceCore_ordinaryCoreNerve (X : SSet.{u}) [X.Quasicategory] :
    IsPullback (equivalenceCore X).ι (equivalenceCoreToOrdinaryCoreNerve X)
      (nerveAdjunction.unit.app X) (nerveMap (Core.inclusion X.HomotopyCategory)) := by
  let A := (equivalenceCore X : SSet.{u})
  let B := nerve (Core X.HomotopyCategory)
  let j : A ⟶ X := (equivalenceCore X).ι
  let k : A ⟶ B := equivalenceCoreToOrdinaryCoreNerve X
  let η : X ⟶ nerve X.HomotopyCategory := nerveAdjunction.unit.app X
  let i : B ⟶ nerve X.HomotopyCategory := nerveMap (Core.inclusion X.HomotopyCategory)
  change IsPullback j k η i
  have hcomm : j ≫ η = k ≫ i := equivalenceCoreToOrdinaryCoreNerve_comm X
  let : B.KanComplex := kanComplex_ordinaryCoreNerve X
  let : Mono i := mono_nerveMap_ordinaryCoreInclusion X
  have hRange (s : PullbackCone η i) : Subcomplex.range s.fst ≤ equivalenceCore X := by
    rintro n _ ⟨x, rfl⟩
    apply mem_equivalenceCore_of_unit_image
    apply range_le_equivalenceCore_of_kanComplex i
    exact ⟨s.snd.app n x, (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition n) x).symm⟩
  let desc (s : PullbackCone η i) : s.pt ⟶ A := Subcomplex.lift s.fst (hRange s)
  have fst_desc (s : PullbackCone η i) : desc s ≫ j = s.fst := Subcomplex.lift_ι _ _
  have snd_desc (s : PullbackCone η i) : desc s ≫ k = s.snd := by
    apply (cancel_mono i).1
    rw [Category.assoc, ← hcomm, ← Category.assoc, fst_desc, s.condition]
  refine IsPullback.of_isLimit' ⟨hcomm⟩ (PullbackCone.IsLimit.mk hcomm desc fst_desc snd_desc ?_)
  intro s l hl _
  exact (cancel_mono j).1 (hl.trans (fst_desc s).symm)

private theorem coreInclusionFunctorToOrdinaryCore_isIso (X : SSet.{u}) [X.Quasicategory] :
    (coreInclusionFunctorToOrdinaryCore X).toFunctor.IsIso := by
  let F := mapHomotopyCategory (equivalenceCore X).ι
  let I := Core.inclusion X.HomotopyCategory
  have faithfulF : F.Faithful := faithful_mapHomotopyCategory_equivalenceCore_ι X
  have bijectiveF : Function.Bijective F.obj := bijective_obj_mapHomotopyCategory_equivalenceCore_ι X
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, bijective_obj := ⟨?_, ?_⟩ }
  · intro x y f g h
    exact faithfulF.map_injective (congrArg I.map h)
  · intro x y g
    have hg : IsIso (I.map g) := inferInstanceAs (IsIso g.iso.hom)
    obtain ⟨f, hf⟩ := (isIso_iff_exists_mapHomotopyCategory_equivalenceCore_ι X (I.map g)).mp hg
    exact ⟨f, Core.hom_ext hf⟩
  · intro x y h
    exact bijectiveF.injective (congrArg Core.of h)
  · rintro ⟨x⟩
    obtain ⟨y, hy⟩ := bijectiveF.surjective x
    exact ⟨y, congrArg Core.mk hy⟩

/-- The projection from the equivalence core to the ordinary-core nerve induces
a strict isomorphism after applying the fundamental-category functor. -/
theorem isIso_hoFunctor_map_equivalenceCoreToOrdinaryCoreNerve (X : SSet.{u}) [X.Quasicategory] :
    IsIso (hoFunctor.map (equivalenceCoreToOrdinaryCoreNerve X)) := by
  let F := coreInclusionFunctorToOrdinaryCore X
  let : F.toFunctor.IsIso := coreInclusionFunctorToOrdinaryCore_isIso X
  let E := F.toFunctor.asIsomorphism
  have hF : IsIso F := ⟨⟨E.inverse.toCatHom, congrArg Functor.toCatHom E.unit_eq.symm,
    congrArg Functor.toCatHom E.counit_eq⟩⟩
  let K := (equivalenceCore X : SSet.{u})
  let D := ordinaryCore X
  let p : K ⟶ nerve D := equivalenceCoreToOrdinaryCoreNerve X
  have h : hoFunctor.map p ≫ nerveAdjunction.counit.app D = F := by
    exact (nerveAdjunction.homEquiv_counit K D p).symm.trans
      ((nerveAdjunction.homEquiv K D).symm_apply_apply F)
  have hCounit : IsIso (nerveAdjunction.counit.app D) := (nerveFunctorCompHoFunctorIso.app D).isIso_hom
  exact @IsIso.of_isIso_fac_right Cat _ _ _ _ (nerveAdjunction.counit.app D)
    (hoFunctor.map p) F hCounit hF h

end SSet
