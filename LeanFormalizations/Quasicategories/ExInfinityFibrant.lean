module

public import LeanFormalizations.Quasicategories.ExInfinity
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import LeanFormalizations.Quasicategories.SubdivisionHornModifiedMaximum
import LeanFormalizations.Quasicategories.SubdivisionHorn
import LeanFormalizations.Quasicategories.SubdivisionHornVertex
import LeanFormalizations.Quasicategories.SubdivisionPosetNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable

/-!
# Kan fibrancy of the sequential extension

The modified maximum on nested subdivision flags gives an extension of the
subdivided last-vertex map of a horn. Under the subdivision-extension
adjunction, this fills every horn at a positive stage after one transition.
Finite presentability of horns then yields fibrancy of the sequential colimit,
as in [Kerodon, Proposition 3.3.6.9](https://kerodon.net/tag/00ZK).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite PartialOrder
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev nerve := PartOrd.nerveFunctor
private abbrev chains := PartOrd.nonemptyFiniteChainsFunctor
private abbrev ordinal (n : ℕ) := SimplexCategory.toPartOrd.{u}.obj ⦋n + 1⦌
private abbrev hornPoset {n : ℕ} (i : Fin (n + 2)) := PartOrd.of (SubdivisionHornSubsets.{u} n i)

private def hornInclusion {n : ℕ} (i : Fin (n + 2)) : hornPoset.{u} i ⟶ chains.obj (ordinal n) :=
  PartOrd.ofHom ⟨Subtype.val, fun _ _ h => h⟩

private def lastVertex (n : ℕ) : chains.obj (ordinal.{u} n) ⟶ ordinal n :=
  PartOrd.ofHom (subdivisionMaximum (n + 1))

private def modifiedMaximum {n : ℕ} (i : Fin (n + 2)) :
    chains.obj (chains.obj (ordinal.{u} n)) ⟶ hornPoset i :=
  PartOrd.ofHom
    { toFun := fun F => ⟨subdivisionHornModifiedFlagMap i F, subdivisionHornModifiedFlagMap_omits i F⟩
      monotone' := fun _ _ h => (subdivisionHornModifiedFlagMap i).monotone h }

private theorem modifiedMaximum_on_horn {n : ℕ} (i : Fin (n + 2)) :
    chains.map (hornInclusion.{u} i) ≫ modifiedMaximum i ≫ hornInclusion i =
      chains.map (hornInclusion i ≫ lastVertex n) := by
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext F
  change subdivisionHornModifiedFlagMap i (F.map (hornInclusion i).hom) =
    (chains.map (hornInclusion i ≫ lastVertex n)).hom F
  have h (subset) (hA : subset ∈ (F.map (hornInclusion i).hom).finset) :
      ∃ k : Fin (n + 2), k ≠ i ∧ ULift.up k ∉ subset.finset := by
    obtain ⟨B, _, rfl⟩ := (NonemptyFiniteChains.mem_map_iff _ _ _).mp hA
    exact B.property
  exact (subdivisionHornModifiedFlagMap_eq_map i _ h).trans
    (congrArg (fun f : chains.obj (hornPoset i) ⟶ chains.obj (ordinal n) => f.hom F)
      (chains.map_comp (hornInclusion i) (lastVertex n)).symm)

private abbrev hornSet {n : ℕ} (i : Fin (n + 2)) := (SSet.horn.{u} (n + 1) i : SSet.{u})
private abbrev simplexSet (n : ℕ) := (Δ[n + 1] : SSet.{u})
private abbrev deltaNerveIso (n : ℕ) : simplexSet.{u} n ≅ nerve.obj (ordinal n) :=
  SSet.stdSimplex.isoNerve (n + 1)

private abbrev sdSimplexIso (n : ℕ) :
    SSet.sd.obj (simplexSet.{u} n) ≅ nerve.obj (chains.obj (ordinal n)) :=
  SSet.stdSimplex.sdIso.app ⦋n + 1⦌

private instance {n : ℕ} (i : Fin (n + 2)) : Mono (nerve.{u}.map (hornInclusion i)) :=
  inferInstanceAs (Mono (subdivisionHornFlagInclusion.{u} n i))

private theorem range_hornInclusion {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range (nerve.{u}.map (hornInclusion i)) = subdivisionHorn (n + 1) i := by
  ext d x
  exact (mem_range_subdivisionHornFlagInclusion_iff (i := i) x).trans
    (mem_subdivisionHorn_iff (i := i) x).symm

private def sdHornNerveIso {n : ℕ} (i : Fin (n + 2)) :
    SSet.sd.obj (hornSet.{u} i) ≅ nerve.obj (hornPoset i) :=
  sdHornIso (n + 1) i ≪≫ SSet.Subcomplex.toSSetFunctor.mapIso (eqToIso (range_hornInclusion i).symm) ≪≫
    (asIso (SSet.Subcomplex.toRange (nerve.map (hornInclusion i)))).symm

private theorem subcomplex_eqToHom_comp_ι {X : SSet.{u}} {B D : X.Subcomplex} (h : B = D) :
    SSet.Subcomplex.toSSetFunctor.map (eqToHom h) ≫ D.ι = B.ι := by
  subst D
  exact Category.id_comp _

@[reassoc]
private theorem sdHornNerveIso_comp {n : ℕ} (i : Fin (n + 2)) :
    (sdHornNerveIso.{u} i).hom ≫ nerve.map (hornInclusion i) =
      SSet.sd.map (SSet.horn (n + 1) i).ι ≫ (sdSimplexIso n).hom := by
  let e := asIso (SSet.Subcomplex.toRange (nerve.{u}.map (hornInclusion i)))
  have h : e.inv ≫ nerve.map (hornInclusion i) =
      (SSet.Subcomplex.range (nerve.map (hornInclusion i))).ι := by
    change e.inv ≫ e.hom ≫ (SSet.Subcomplex.range (nerve.map (hornInclusion i))).ι = _
    exact e.inv_hom_id_assoc _
  change (sdHornIso (n + 1) i).hom ≫
      SSet.Subcomplex.toSSetFunctor.map (eqToHom (range_hornInclusion i).symm) ≫
      e.inv ≫ nerve.map (hornInclusion i) = _
  erw [h]
  have h' := subcomplex_eqToHom_comp_ι (range_hornInclusion.{u} i).symm
  erw [h', sdHornIso_hom_ι]
  rfl

private abbrev sdTwiceSimplexIso (n : ℕ) :
    SSet.sd.obj (SSet.sd.obj (simplexSet.{u} n)) ≅ nerve.obj (chains.obj (chains.obj (ordinal n))) :=
  SSet.sd.mapIso (sdSimplexIso n) ≪≫ sdPosetNerveIso.app (chains.obj (ordinal n))

private abbrev sdTwiceHornIso {n : ℕ} (i : Fin (n + 2)) :
    SSet.sd.obj (SSet.sd.obj (hornSet.{u} i)) ≅ nerve.obj (chains.obj (hornPoset i)) :=
  SSet.sd.mapIso (sdHornNerveIso i) ≪≫ sdPosetNerveIso.app (hornPoset i)

private theorem sdPosetNerveIso_naturality {P R : PartOrd.{u}} (f : P ⟶ R) :
    SSet.sd.map (nerve.map f) ≫ sdPosetNerveIso.hom.app R =
      sdPosetNerveIso.hom.app P ≫ nerve.map (chains.map f) :=
  sdPosetNerveIso.hom.naturality f

@[reassoc]
private theorem sdTwiceHornIso_comp {n : ℕ} (i : Fin (n + 2)) :
    SSet.sd.map (SSet.sd.map (SSet.horn.{u} (n + 1) i).ι) ≫ (sdTwiceSimplexIso n).hom =
      (sdTwiceHornIso i).hom ≫ nerve.map (chains.map (hornInclusion i)) := by
  change SSet.sd.map (SSet.sd.map (SSet.horn (n + 1) i).ι) ≫
      SSet.sd.map (sdSimplexIso n).hom ≫ sdPosetNerveIso.hom.app (chains.obj (ordinal n)) =
    (SSet.sd.map (sdHornNerveIso i).hom ≫ sdPosetNerveIso.hom.app (hornPoset i)) ≫
      nerve.map (chains.map (hornInclusion i))
  rw [← Functor.map_comp_assoc, ← sdHornNerveIso_comp, Functor.map_comp, Category.assoc,
    sdPosetNerveIso_naturality, Category.assoc]

private theorem sd_standard_nerve_inv (n : ℕ) :
    SSet.sd.map (deltaNerveIso.{u} n).inv ≫ (sdSimplexIso n).hom =
      sdPosetNerveIso.hom.app (ordinal n) := by
  have h := sdPosetNerveIso_hom_simplex.{u} (n := ⦋n + 1⦌) (𝟙 (ordinal.{u} n))
  simp only [PartOrd.nerveFunctor.map_id, PartOrd.nonemptyFiniteChainsFunctor.map_id] at h
  let T := (sdSimplexIso.{u} n).symm ≪≫ SSet.sd.mapIso (deltaNerveIso.{u} n)
  change (sdSimplexIso n).inv ≫ SSet.sd.map ((deltaNerveIso n).hom ≫ 𝟙 _) ≫
    sdPosetNerveIso.hom.app (ordinal n) = 𝟙 _ at h
  rw [Category.comp_id] at h
  have ht : T.hom ≫ sdPosetNerveIso.hom.app (ordinal n) = 𝟙 _ :=
    (Category.assoc _ _ _).trans h
  have hi : inv T.hom = T.inv := IsIso.inv_eq_of_inv_hom_id T.inv_hom_id
  exact hi.symm.trans (IsIso.inv_eq_of_hom_inv_id ht)

@[reassoc]
private theorem sdLastVertex_std_comparison (n : ℕ) :
    SSet.sd.map (sdLastVertex.{u}.app (simplexSet n)) ≫ (sdSimplexIso n).hom =
      (sdTwiceSimplexIso n).hom ≫ nerve.map (chains.map (lastVertex n)) := by
  have h : sdLastVertex.{u}.app (simplexSet n) =
      (sdSimplexIso n).hom ≫ nerve.map (lastVertex n) ≫ (deltaNerveIso n).inv := by
    rw [← cancel_epi (sdSimplexIso n).inv, Iso.inv_hom_id_assoc]
    exact sdLastVertex_stdSimplex ⦋n + 1⦌
  rw [h]
  change SSet.sd.map ((sdSimplexIso n).hom ≫ nerve.map (lastVertex n) ≫ (deltaNerveIso n).inv) ≫
      (sdSimplexIso n).hom =
    (SSet.sd.map (sdSimplexIso n).hom ≫ sdPosetNerveIso.hom.app (chains.obj (ordinal n))) ≫ _
  rw [SSet.sd.map_comp (sdSimplexIso n).hom,
    SSet.sd.map_comp (nerve.map (lastVertex n)) (deltaNerveIso n).inv]
  simp only [Category.assoc]
  rw [sd_standard_nerve_inv n, sdPosetNerveIso_naturality (lastVertex n)]

/-- The double subdivision of a simplex extends the subdivided last-vertex map of its horn. -/
@[no_expose]
def subdivisionHornDoubleLift {n : ℕ} (i : Fin (n + 2)) :
    SSet.sd.obj (SSet.sd.obj (Δ[n + 1] : SSet.{u})) ⟶ SSet.sd.obj Λ[n + 1, i] :=
  (sdTwiceSimplexIso n).hom ≫ nerve.map (modifiedMaximum i) ≫ (sdHornNerveIso i).inv

theorem subdivisionHornDoubleLift_fac {n : ℕ} (i : Fin (n + 2)) :
    SSet.sd.map (SSet.sd.map (SSet.horn.{u} (n + 1) i).ι) ≫ subdivisionHornDoubleLift i =
      SSet.sd.map (sdLastVertex.app (Λ[n + 1, i] : SSet.{u})) := by
  rw [← cancel_mono ((sdHornNerveIso i).hom ≫ nerve.map (hornInclusion i))]
  simp only [subdivisionHornDoubleLift, Category.assoc, Iso.inv_hom_id_assoc, sdTwiceHornIso_comp_assoc]
  rw [← nerve.map_comp_assoc, ← nerve.map_comp, Category.assoc, modifiedMaximum_on_horn]
  have hNat : SSet.sd.map (SSet.horn.{u} (n + 1) i).ι ≫ sdLastVertex.app (simplexSet n) =
      sdLastVertex.app (hornSet i) ≫ (SSet.horn (n + 1) i).ι := sdLastVertex.naturality _
  rw [sdHornNerveIso_comp, ← SSet.sd.map_comp_assoc, ← hNat, SSet.sd.map_comp, Category.assoc,
    sdLastVertex_std_comparison, sdTwiceHornIso_comp_assoc, ← nerve.map_comp, ← chains.map_comp]

/-- An `Ex`-valued horn acquires a lift after the next last-vertex transition. -/
theorem exists_exHornExtension {n : ℕ} (i : Fin (n + 2)) {Y : SSet.{u}}
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ SSet.ex.obj Y) :
    ∃ g : Δ[n + 1] ⟶ SSet.ex.obj (SSet.ex.obj Y),
      (SSet.horn (n + 1) i).ι ≫ g = f ≫ exUnit.app (SSet.ex.obj Y) := by
  let adj := SSet.sdExAdjunction.{u}
  let f' := (adj.homEquiv (hornSet i) Y).symm f
  let g' := adj.homEquiv (SSet.sd.obj (simplexSet n)) Y (subdivisionHornDoubleLift i ≫ f')
  let g := adj.homEquiv (simplexSet n) (SSet.ex.obj Y) g'
  refine ⟨g, ?_⟩
  apply (adj.homEquiv (hornSet i) (SSet.ex.obj Y)).symm.injective
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm]
  simp only [g, Equiv.symm_apply_apply]
  change SSet.sd.map (SSet.horn (n + 1) i).ι ≫ g' =
    SSet.sd.map f ≫ (SSet.sdExAdjunction.homEquiv _ _).symm (exUnit.app (SSet.ex.obj Y))
  rw [exUnit_adjoint, sdLastVertex.naturality f]
  apply (adj.homEquiv (SSet.sd.obj (hornSet i)) Y).symm.injective
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm]
  change SSet.sd.map (SSet.sd.map (SSet.horn (n + 1) i).ι) ≫
      (adj.homEquiv _ _).symm (adj.homEquiv _ _ (subdivisionHornDoubleLift i ≫ f')) =
    SSet.sd.map (sdLastVertex.app (hornSet i)) ≫ f'
  rw [Equiv.symm_apply_apply, ← Category.assoc, subdivisionHornDoubleLift_fac]

/-- Kan's sequential extension is fibrant for every initial simplicial set. -/
theorem kanComplex_exInfinity (initial : SSet.{u}) : (exInfinity.obj initial).KanComplex := by
  apply (HomotopicalAlgebra.isFibrant_iff _).2
  constructor
  rw [SSet.modelCategoryQuillen.fibrations_eq]
  intro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {top _} _ => ?_⟩
  let domain : SSet.{u} := hornSet i
  let : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op domain)) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits (coyoneda.obj (op domain))
  let : IsFinitelyPresentable.{0} domain :=
    (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := domain)).2 inferInstance
  change domain ⟶ (exInfinityCocone initial).pt at top
  obtain ⟨k, topAtStage, hTop⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit (exInfinityIsColimit initial) top
  change domain ⟶ (exIterate k).obj initial at topAtStage
  change topAtStage ≫ (exInfinityι k).app initial = top at hTop
  -- A horn factored through stage zero may need the first transition before it can fill.
  obtain ⟨fill, hFill⟩ := exists_exHornExtension i
    (topAtStage ≫ exUnit.app ((exIterate k).obj initial))
  change simplexSet n ⟶ (exIterate (k + 2)).obj initial at fill
  refine ⟨⟨fill ≫ (exInfinityι (k + 2)).app initial, ?_, terminal.hom_ext _ _⟩⟩
  erw [← Category.assoc, hFill]
  simp only [Category.assoc]
  change topAtStage ≫ exUnit.app ((exIterate k).obj initial) ≫
    exUnit.app ((exIterate (k + 1)).obj initial) ≫ (exInfinityι (k + 2)).app initial = top
  exact (congrArg (fun z => topAtStage ≫ exUnit.app ((exIterate k).obj initial) ≫ z)
    (exInfinityι_succ (k + 1) initial)).trans
      ((congrArg (fun z => topAtStage ≫ z) (exInfinityι_succ k initial)).trans hTop)

end

end LeanFormalizations.Quasicategories
