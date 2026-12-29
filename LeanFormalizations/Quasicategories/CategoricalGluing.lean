module

public import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Cobase change of categorical equivalences along monomorphisms

Test the actual pushout by restriction into quasicategories. On equivalence
cores this is a pullback of Kan complexes, and the monomorphism gives a
Kan fibration after restriction. Thus the other restriction retains its
homotopy inverse after base change. See Lurie, HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem hoIsoClasses_congr_of_kanHomotopy {X Y : SSet.{u}} [Y.KanComplex]
    {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    (hoFunctor ⋙ isomorphismClasses).map f = (hoFunctor ⋙ isomorphismClasses).map g := by
  apply ConcreteCategory.hom_ext
  intro a
  induction a using Quotient.inductionOn with
  | _ a =>
    induction a using HomotopyCategory.rec with
    | mk x =>
      let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
      let t : (Δ[1] : SSet.{u}) ⟶ X ⊗ Δ[1] := lift (SSet.const x) (𝟙 _)
      have h₀ : stdSimplex.δ (1 : Fin 2) ≫ t = v ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [t, v, ← SSet.yonedaEquiv_symm_zero]
        · simp [t, stdSimplex.δ_one_eq_const, SSet.comp_const]
      have h₁ : stdSimplex.δ (0 : Fin 2) ≫ t = v ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [t, v, ← SSet.yonedaEquiv_symm_zero]
        · simp [t, stdSimplex.δ_zero_eq_const, SSet.comp_const]
      let σ := SSet.yonedaEquiv (t ≫ H.h)
      have s₀ : Y.δ 1 σ = f.app _ x := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h₀, Category.assoc, H.h₀,
          SSet.yonedaEquiv_comp]
        simp only [v, Equiv.apply_symm_apply]
      have s₁ : Y.δ 0 σ = g.app _ x := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h₁, Category.assoc, H.h₁,
          SSet.yonedaEquiv_comp]
        simp only [v, Equiv.apply_symm_apply]
      have hmem : σ ∈ (equivalenceCore Y).obj (op ⦋1⦌) :=
        range_le_equivalenceCore_of_kanComplex (𝟙 Y) _ ⟨σ, rfl⟩
      obtain ⟨inv⟩ := edge_mem_equivalenceCore_iff.mp hmem
      apply Quotient.sound
      change Nonempty (HomotopyCategory.mk (f.app _ x) ≅ HomotopyCategory.mk (g.app _ x))
      rw [← s₀, ← s₁]
      refine ⟨⟨HomotopyCategory.homMk (Edge.mk' σ), HomotopyCategory.homMk inv.inv, ?_, ?_⟩⟩
      · simpa using HomotopyCategory.homMk_comp_homMk inv.homInvId
      · simpa using HomotopyCategory.homMk_comp_homMk inv.invHomId

/-- A simplicial homotopy inverse between Kan complexes yields a bijection
of isomorphism classes of vertices in the homotopy categories. -/
theorem bijective_hoIsoClasses_of_kanHomotopyInverse {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] {f : X ⟶ Y} (h : HasSimplicialHomotopyInverse f) :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map f) := by
  obtain ⟨r, ⟨hr₀⟩, ⟨hr₁⟩⟩ := h
  let F := hoFunctor ⋙ isomorphismClasses
  apply (CategoryTheory.isIso_iff_bijective _).1
  refine ⟨⟨F.map r, ?_, ?_⟩⟩
  · rw [← F.map_comp, hoIsoClasses_congr_of_kanHomotopy hr₀, F.map_id]
  · rw [← F.map_comp, hoIsoClasses_congr_of_kanHomotopy hr₁, F.map_id]

/-- A bijection on isomorphism classes of the cores gives a bijection on
isomorphism classes of the original quasicategories. -/
theorem bijective_hoIsoClasses_of_bijective_equivalenceCoreMap {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y)
    (h : Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map (equivalenceCoreMap f))) :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map f) := by
  let F := hoFunctor ⋙ isomorphismClasses
  let : IsIso (F.map (equivalenceCore X).ι) :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_hoIsoClasses_equivalenceCore_inclusion X)
  let : IsIso (F.map (equivalenceCore Y).ι) :=
    (CategoryTheory.isIso_iff_bijective _).2 (bijective_hoIsoClasses_equivalenceCore_inclusion Y)
  let : IsIso (F.map (equivalenceCoreMap f)) := (CategoryTheory.isIso_iff_bijective _).2 h
  let : IsIso (F.map (equivalenceCore X).ι ≫ F.map f) := by
    rw [← F.map_comp, ← equivalenceCoreMap_ι, F.map_comp]
    infer_instance
  exact (CategoryTheory.isIso_iff_bijective _).1 (IsIso.of_isIso_comp_left (F.map (equivalenceCore X).ι) _)

end LeanFormalizations.Quasicategories

namespace SSet

open LeanFormalizations.Quasicategories

/-- In an actual pushout of a categorical equivalence along a simplicial
monomorphism, the resulting cobase change is a categorical equivalence. -/
theorem categoricalEquivalences_of_isPushout_of_mono {A B C D : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (h : IsPushout f g i j) (hf : categoricalEquivalences f) [Mono g] :
    categoricalEquivalences j := by
  intro Q _
  let f' := (pre f).app Q
  let g' := (pre g).app Q
  let j' := (pre j).app Q
  let u := equivalenceCoreMap f'
  let v := equivalenceCoreMap g'
  have hIso := quasicategoryIsofibrations_pre_of_mono g Q
  let : Fibration v := fibration_equivalenceCoreMap_of_quasicategoryIsofibrations g' hIso
  have hcore := isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (isPullback_pre_of_isPushout h Q) hIso
  have hu := hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences
    ((categoricalEquivalences_iff_pre f).1 hf Q)
  let : ((equivalenceCore ((ihom B).obj Q)) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  let : ((equivalenceCore ((ihom A).obj Q)) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  let : ((equivalenceCore ((ihom C).obj Q)) : SSet.{u}).KanComplex :=
    kanComplex_equivalenceCore _
  have hp := hasSimplicialHomotopyInverse_pullback_snd_of_fibration u v hu
  let : Fibration (pullback.fst u v) := by
    exact (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback u v).flip
        ((SSet.modelCategoryQuillen.fibration_iff v).1 inferInstance))
  let : (pullback u v).KanComplex := isFibrant_of_fibration (pullback.fst u v)
  let e := hcore.isoPullback
  let F := hoFunctor ⋙ isomorphismClasses
  have hbij := bijective_hoIsoClasses_of_kanHomotopyInverse hp
  let : IsIso (F.map (pullback.snd u v)) := (CategoryTheory.isIso_iff_bijective _).2 hbij
  have he : e.hom ≫ pullback.snd u v = equivalenceCoreMap j' := hcore.isoPullback_hom_snd
  have hmap : Function.Bijective (F.map (equivalenceCoreMap j')) := by
    apply (CategoryTheory.isIso_iff_bijective _).1
    rw [← he, F.map_comp]
    infer_instance
  exact bijective_hoIsoClasses_of_bijective_equivalenceCoreMap j' hmap

end SSet
