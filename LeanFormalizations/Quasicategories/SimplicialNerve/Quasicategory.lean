/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors

Source: https://github.com/TauCetiProject/TauCeti/blob/38562b7210f11a7569af0bf99309755482b1108c/TauCeti/AlgebraicTopology/SimplicialNerve/Quasicategory.lean
Changes: relocated the imports and added the relative nerve lifting theorem.
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Gluing

/-!
# The simplicial nerve of a locally Kan simplicial category is a quasicategory

Let `C` be a simplicial category all of whose mapping simplicial sets are Kan complexes. We show
that its simplicial (homotopy coherent) nerve `SimplicialNerve C` is a quasicategory. This is the
basic source of quasicategories from simplicial categories, for instance from simplicial categories
of Kan complexes or of fibrant-cofibrant objects of a simplicial model category.

An `m`-simplex of `SimplicialNerve C` is a simplicial functor `C[Δ^m] ⥤ C` out of the simplicial
thickening of `Fin (m + 1)`. A map `σ₀ : Λ[n + 2, i] ⟶ SimplicialNerve C` from an inner horn has
faces `σ j : C[Δ^{n+1}] ⥤ C` for `j ≠ i`, which agree on the faces of codimension two. We glue them
to a simplicial functor `C[Λ^{n+2}_i] ⥤ C` out of the rigidified horn `TauCeti.HornThickening` by
`TauCeti.HornThickening.exists_desc`, extend it to `C[Δ^{n+2}]` by
`TauCeti.HornThickening.exists_extension`, and obtain a filler of `σ₀`.

The same horn comparison also identifies the faces in a relative lifting
square. A simplicial functor inducing Kan fibrations on mapping simplicial
sets then induces an inner fibration of nerves.

## Main declarations

* `CategoryTheory.SimplicialNerve.quasicategory`: the simplicial nerve of a simplicial category
  whose mapping simplicial sets are Kan complexes is a quasicategory.
* `CategoryTheory.SimplicialNerve.innerFibration_map`: the relative lifting
  theorem for the actual induced map of nerves.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 1.1.5.10 and Remark 1.1.5.11.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra

universe v u

namespace CategoryTheory.SimplicialNerve

open TauCeti SSet.modelCategoryQuillen
open scoped Simplicial

private theorem exists_hornThickening_desc {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {n : ℕ} {i : Fin (n + 3)} (h₀ : 0 < i) (h₁ : i < Fin.last (n + 2))
    (σ₀ : (Λ[n + 2, i] : SSet.{max u v}) ⟶ SimplicialNerve C) :
    ∃ F : EnrichedFunctor SSet (HornThickening (ULift.{v} (Fin (n + 3))) ⟨i⟩) C,
      ∀ j hj, (HornThickening.δ j hj).comp SSet F = σ₀.app _ (SSet.horn.face i j hj) := by
  have key (j : Fin (n + 3)) (hj : j ≠ i) (m : Fin (n + 2)) :
      SSet.yonedaEquiv (SSet.stdSimplex.δ m ≫ SSet.horn.ι i j hj ≫ σ₀) =
        (SimplicialNerve C).δ m (σ₀.app _ (SSet.horn.face i j hj)) := by
    rw [← SSet.yonedaEquiv.symm_apply_apply (SSet.horn.ι i j hj ≫ σ₀),
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      SSet.horn.yonedaEquiv_ι]
  exact HornThickening.exists_desc h₀ h₁ (fun j hj ↦ σ₀.app _ (SSet.horn.face i j hj))
    fun j k hj hk hjk ↦ by
      have := congrArg SSet.yonedaEquiv
        ((SSet.horn.isCompatible_iff _).1 (SSet.horn.IsCompatible.of_hom σ₀) j k hj hk hjk)
      rwa [key, key] at this

/-- The simplicial nerve of a simplicial category whose mapping simplicial sets are Kan complexes
is a quasicategory. -/
instance quasicategory (C : Type u) [Category.{v} C] [SimplicialCategory C]
    [∀ a b : C, SSet.KanComplex (a ⟶[SSet] b)] : SSet.Quasicategory (SimplicialNerve C) := by
  refine SSet.quasicategory_of_filler _ fun n i σ₀ h₀ h₁ ↦ ?_
  obtain ⟨F, hF⟩ := exists_hornThickening_desc h₀ h₁ σ₀
  obtain ⟨G, hG⟩ := HornThickening.exists_extension (c := (⟨i⟩ : ULift.{v} (Fin (n + 3))))
    (bot_lt_iff_ne_bot.2 fun h ↦ h₀.ne' (congrArg ULift.down h))
    (lt_top_iff_ne_top.2 fun h ↦ h₁.ne (congrArg ULift.down h)) F
  refine ⟨G, fun j hj ↦ ?_⟩
  -- The `j`-th face of `G` is `G` precomposed with the coface functor, by definition of the
  -- simplicial nerve, and composition of simplicial functors is associative by definition.
  rw [← hF j hj, ← hG]
  exact (congrArg (fun F ↦ EnrichedFunctor.comp SSet F G) (HornThickening.δ_comp_ι j hj)).symm

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]

/-- The actual simplicial nerve map acts by postcomposition on every simplex. -/
@[expose]
def map (P : EnrichedFunctor SSet C D) : SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := ↾fun F ↦ F.comp SSet P
  naturality _ _ _ := rfl

/-- A simplicial functor inducing Kan fibrations on all its mapping simplicial
sets induces an inner fibration of simplicial nerves (HTT 1.1.5.11). -/
theorem innerFibration_map (P : EnrichedFunctor SSet C D)
    [∀ x y, Fibration (P.map x y)] : SSet.InnerFibration (map P) := by
  rw [SSet.innerFibration_iff]
  intro A B m hm
  obtain ⟨i, h₀, h₁⟩ := hm
  rename_i n
  refine ⟨fun {σ₀ τ} sq ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_hornThickening_desc h₀ h₁ σ₀
  let G := SSet.yonedaEquiv τ
  have square :
      (HornThickening.ι _ _).comp SSet G = F.comp SSet P := by
    apply HornThickening.enrichedFunctor_ext h₀ h₁
    intro j hj
    have faceEquation := congrArg SSet.yonedaEquiv
      (congrArg (SSet.horn.ι i j hj ≫ ·) sq.w)
    rw [← Category.assoc, SSet.yonedaEquiv_comp (SSet.horn.ι i j hj ≫ σ₀),
      SSet.yonedaEquiv_comp (SSet.horn.ι i j hj), SSet.horn.yonedaEquiv_ι,
      ← Category.assoc, SSet.horn.ι_ι,
      ← SSet.yonedaEquiv.symm_apply_apply τ, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply] at faceEquation
    rw [← hF j hj] at faceEquation
    change ((HornThickening.δ j hj).comp SSet F).comp SSet P =
      (SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).comp SSet G
      at faceEquation
    rw [← HornThickening.δ_comp_ι] at faceEquation
    exact faceEquation.symm
  obtain ⟨L, hL, hP⟩ := HornThickening.exists_extension_over
    (c := (⟨i⟩ : ULift.{v} (Fin (n + 3))))
    (bot_lt_iff_ne_bot.2 fun h ↦ h₀.ne' (congrArg ULift.down h))
    (lt_top_iff_ne_top.2 fun h ↦ h₁.ne (congrArg ULift.down h)) F P G square
  let L' : (SimplicialNerve C) _⦋n + 2⦌ := L
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm L', fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply SSet.horn.hom_ext'
    intro j hj
    rw [← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.horn.yonedaEquiv_ι, ← hF j hj, ← hL]
    exact (congrArg (fun K ↦ EnrichedFunctor.comp SSet K L) (HornThickening.δ_comp_ι j hj)).symm
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hP

end CategoryTheory.SimplicialNerve

end
