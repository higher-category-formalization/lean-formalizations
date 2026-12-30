module

public import RiehlVerity.InfinityCosmos.RepresentableAdjunction
public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import LeanFormalizations.InfinityCosmos.SimplicialExponential
import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction

/-!
# The underlying quasicategory of an object in an ∞-cosmos

[Elements, Proposition 1.3.4(i)–(ii)](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=42)
and [Definition 1.3.10](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=44).
The ordinary functor followed by inclusion is enriched coyoneda.
On cotensors the comparison first applies the source hom isomorphism,
then the exponential comparison. Changing the probe conjugates the
curried composition maps by isomorphisms before passage to homotopy.

Mathlib [enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean)
by Joël Riou (copyright 2024),
[conical limits](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean)
by Jon Eugster, Dagur Asgeirsson and Emily Riehl (copyright 2025 Jon Eugster),
[preservation and reflection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean)
by Kim Morrison, Reid Barton, Bhavik Mehta and Jakob von Raumer (copyright 2018 Kim Morrison),
[closed adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright 2020 Kim Morrison),
[composition of morphism properties](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean)
by Andrew Yang, Joël Riou and Aras Ergus (copyright 2022 Andrew Yang),
[full subcategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/ObjectProperty/FullSubcategory.lean)
by Kim Morrison, Reid Barton and Joël Riou (copyright 2017 Kim Morrison), and
[terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean)
by Kim Morrison and Bhavik Mehta (copyright 2019 Kim Morrison).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory Limits

universe v u j k

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (X : C)

local notation "G" => underlyingFunctor (enrichedRepresentable K X)

set_option backward.isDefEq.respectTransparency false in
private theorem preservesConical {J : Type j} [Category.{k} J] (d : J ⥤ C)
    [HasConicalLimit SSet.{v} d] : PreservesLimit d G := by
  let i : eCoyoneda SSet.{v} X ≅ G ⋙ ObjectProperty.ι SSet.Quasicategory :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro A B f
      rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp,
        Functor.comp_map, enrichedRepresentable_map]
      rfl)
  let := preservesLimit_of_natIso d i
  exact preservesLimit_of_reflects_of_preserves _ (ObjectProperty.ι SSet.Quasicategory)

set_option backward.isDefEq.respectTransparency false in
private theorem preservesCotensor (W : SSet.{v}) (A : C) (Y : SSet.QCat.{v}) :
    IsIso (cotensorComparison ((K.cotensor W A).eval ≫
      (enrichedRepresentable K X).map (K.cotensor W A).obj A) Y) := by
  let T := K.cotensor W A
  let e := T.homIso X
  let c := cotensorComparison (exponentialCotensorEval W (sHom X A)) Y.obj
  have : IsIso c := isIso_exponentialCotensorComparison W Y.obj (sHom X A)
  let ev := T.eval ≫ curry (sHomComp X T.obj A)
  suffices h : cotensorComparison ev Y.obj = (ihom Y.obj).map e.hom ≫ c by
    have h₁ : IsIso (cotensorComparison ev Y.obj) := by rw [h]; infer_instance
    exact h₁
  apply uncurry_injective (A := W)
  apply uncurry_injective (A := Y.obj)
  rw [cotensorComparison, uncurry_curry, uncurry_natural_left ((ihom Y.obj).map e.hom) c]
  unfold c
  rw [cotensorComparison, uncurry_curry]
  simp only [uncurry_eq]
  ext n z
  rcases z with ⟨y, w, f⟩
  let t := f.app n (𝟙 n) y
  change (ev.app n w).app n (𝟙 n) t =
    ((exponentialCotensorEval W (sHom X A)).app n w).app n (𝟙 n) (e.hom.app n t)
  change (sHomComp X T.obj A).app n (t, (sHom T.obj A).map (𝟙 n) (T.eval.app n w)) =
    (e.hom.app n t).app n (𝟙 n) (W.map (𝟙 n) w)
  rw [W.map_id, (sHom T.obj A).map_id]
  change _ = (sHomComp X T.obj A).app n ((sHom X T.obj).map (𝟙 n) t, T.eval.app n w)
  rw [(sHom X T.obj).map_id]
  rfl


/-- Elements 1.3.4(i) and, at a terminal probe, (ii). This retains the
native enriched action by postcomposition on the functor spaces. -/
def representableCosmological : CosmologicalFunctor K quasicategoryInfinityCosmos.{v} where
  enriched := enrichedRepresentable K X
  preservesIsofibrations {A B} f hf := by
    erw [enrichedRepresentable_map, quasicategoryInfinityCosmos_isofibrations_iff]
    exact K.representable_isofibration X hf
  preservesTerminal := by
    let : HasConicalTerminal SSet.{v} C := K.terminal
    exact ⟨fun {d} ↦ preservesConical K X d⟩
  preservesProducts I := by
    let : HasConicalLimitsOfShape (Discrete I) SSet.{v} C := K.products I
    exact ⟨fun {d} ↦ preservesConical K X d⟩
  preservesPullback f g hf := by
    let : HasConicalPullback SSet.{v} f g := K.pullback f g hf
    exact preservesConical K X _
  preservesTower d h := by
    let : HasConicalLimit SSet.{v} d := K.tower d h
    exact preservesConical K X d
  preservesCotensor := by exact preservesCotensor K X

/-- Elements 1.3.10. The underlying quasicategory functor is a cosmological
biequivalence. Any single choice of terminal object suffices by the criterion below. -/
def IsCosmosOfInfinityOneCategories : Prop :=
  ∀ T : C, IsTerminal T → (representableCosmological K T).IsBiequivalence


private theorem localSquare {X Y : C} (i : X ≅ Y) (A B : C) :
    (enrichedRepresentable K Y).map A B ≫ (ihom (sHom Y A)).map
        (SimplicialExponential.precomposeIso i B).hom =
      (enrichedRepresentable K X).map A B ≫ (pre (SimplicialExponential.precomposeIso i A).hom).app
        (sHom X B) := by
  change curry (sHomComp Y A B) ≫ (ihom (sHom Y A)).map _ =
    curry (sHomComp X A B) ≫ (pre _).app (sHom X B)
  apply uncurry_injective (A := sHom Y A)
  rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry]
  exact eComp_eHomWhiskerRight SSet.{v} i.hom A B

private theorem pre_iso {U V : SSet.{v}} (e : U ≅ V) (Z : SSet.{v}) :
    IsIso ((pre e.hom).app Z) := by
  refine ⟨(pre e.inv).app Z, ?_, ?_⟩
  · rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  · rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

private theorem changeProbe {X Y : C} (i : X ≅ Y)
    (h : (representableCosmological K X).IsBiequivalence) :
    (representableCosmological K Y).IsBiequivalence := by
  constructor
  · intro Z
    obtain ⟨A, f, hf⟩ := h.essSurj Z
    let e : functorQCat K Y A ≅ functorQCat K X A :=
      ObjectProperty.isoMk SSet.Quasicategory (SimplicialExponential.precomposeIso i A)
    refine ⟨A, e.hom ≫ f, ?_⟩
    intro W
    let R := eCoyoneda SSet.{v} W
    have hi := SSet.categoricalEquivalences.of_isIso (R.map e.hom)
    erw [R.map_comp]
    exact SSet.categoricalEquivalences.comp_mem _ _ hi (hf W)
  · intro A B
    have : IsIso ((pre (SimplicialExponential.precomposeIso i A).hom).app (sHom X B)) :=
      pre_iso _ _
    have hr := SSet.categoricalEquivalences.of_isIso
      ((pre (SimplicialExponential.precomposeIso i A).hom).app (sHom X B))
    have hl := SSet.categoricalEquivalences.of_isIso
      ((ihom (sHom Y A)).map (SimplicialExponential.precomposeIso i B).hom)
    have H := SSet.categoricalEquivalences.comp_mem ((enrichedRepresentable K X).map A B) _
      (h.localEquivalence A B) hr
    rw [← localSquare] at H
    exact SSet.categoricalEquivalences.of_postcomp _ _ hl H


/-- Probe independence holds for any isomorphism, at the level of the full
simplicial hom maps, before passing to homotopy categories. -/
theorem representableCosmological_iff_of_iso {X Y : C} (i : X ≅ Y) :
    (representableCosmological K X).IsBiequivalence ↔
      (representableCosmological K Y).IsBiequivalence :=
  ⟨changeProbe K i, changeProbe K i.symm⟩

/-- A single terminal probe suffices in Definition 1.3.10. -/
theorem isCosmosOfInfinityOneCategories_iff {T : C} (hT : IsTerminal T) :
    IsCosmosOfInfinityOneCategories K ↔ (representableCosmological K T).IsBiequivalence :=
  ⟨fun h ↦ h T hT, fun h _ hU ↦ changeProbe K (hT.uniqueUpToIso hU) h⟩

end
end LeanFormalizations.InfinityCosmos
