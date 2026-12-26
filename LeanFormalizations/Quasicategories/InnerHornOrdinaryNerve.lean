module

public import Mathlib.AlgebraicTopology.Quasicategory.Nerve
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Inner horns and the ordinary nerve

Cisinski, Higher Categories and Homotopical Algebra, 3.2.7.
Restriction into an ordinary nerve has unique inner horn fillers.
The actual induced functor on homotopy categories is a strict category
isomorphism, and every map from a quasicategory into an ordinary nerve
is an inner fibration.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- The actual consecutive edge of a standard simplex lifts to its inner
horn via the original spine, with its original composite read back. -/
theorem innerHorn_spineEdge_lift {n : ℕ} (i : Fin (n + 3))
    (h₀ : 0 < i) (hₙ : i < Fin.last (n + 2)) (j : Fin (n + 2)) :
    SSet.stdSimplex.map (SimplexCategory.mkOfSucc j) =
      (SSet.yonedaEquiv.symm ((SSet.horn.spineId.{u} i h₀ hₙ).arrow j) :
        Δ[1] ⟶ (Λ[n + 2, i] : SSet.{u})) ≫ Λ[n + 2, i].ι := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkOfSucc j) =
    (SSet.stdSimplex.spineId (n + 2)).arrow j
  ext k
  fin_cases k
  · rfl
  · rfl

/-- A morphism into an ordinary nerve is uniquely determined by its
restriction to an actual inner horn. Existence uses nerve fibrancy,
uniqueness the actual consecutive edges in the horn and strict Segal. -/
theorem ordinaryNerve_innerHorn_restriction_bijective
    (C : Type u) [Category.{v} C] {n : ℕ} (i : Fin (n + 3))
    (h₀ : 0 < i) (hₙ : i < Fin.last (n + 2)) :
    Function.Bijective (fun f : Δ[n + 2] ⟶ CategoryTheory.nerve C => Λ[n + 2, i].ι ≫ f) := by
  refine ⟨?_, ?_⟩
  · intro f g h
    apply SSet.yonedaEquiv.injective
    apply (CategoryTheory.Nerve.strictSegal C).spineInjective
    apply SSet.Path.ext'
    intro j
    change (CategoryTheory.nerve C).map (SimplexCategory.mkOfSucc j).op (SSet.yonedaEquiv f) =
      (CategoryTheory.nerve C).map (SimplexCategory.mkOfSucc j).op (SSet.yonedaEquiv g)
    simp only [SSet.yonedaEquiv_naturality]
    change Λ[n + 2, i].ι ≫ f = Λ[n + 2, i].ι ≫ g at h
    rw [innerHorn_spineEdge_lift i h₀ hₙ j, Category.assoc, Category.assoc, h]
  · intro f
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h₀ hₙ f
    exact ⟨g, hg.symm⟩

/-- The actual functor on homotopy categories of the inner horn inclusion
is an isomorphism in Cat, not just an equivalence of categories. -/
theorem hoFunctor_innerHornInclusion_isIso {n : ℕ} (i : Fin (n + 3))
    (h₀ : 0 < i) (hₙ : i < Fin.last (n + 2)) :
    IsIso (SSet.hoFunctor.{u}.map (Λ[n + 2, i].ι)) := by
  apply CategoryTheory.isIso_of_coyoneda_map_bijective
  intro T
  let eD : (SSet.hoFunctor.obj (Δ[n + 2] : SSet.{u}) ⟶ T) ≃
      ((Δ[n + 2] : SSet.{u}) ⟶ CategoryTheory.nerve T) :=
    CategoryTheory.nerveAdjunction.{u}.homEquiv (Δ[n + 2] : SSet.{u}) T
  let eH : (SSet.hoFunctor.obj (Λ[n + 2, i] : SSet.{u}) ⟶ T) ≃
      ((Λ[n + 2, i] : SSet.{u}) ⟶ CategoryTheory.nerve T) :=
    CategoryTheory.nerveAdjunction.{u}.homEquiv (Λ[n + 2, i] : SSet.{u}) T
  have hb := ordinaryNerve_innerHorn_restriction_bijective T i h₀ hₙ
  have nat (f : SSet.hoFunctor.obj (Δ[n + 2] : SSet.{u}) ⟶ T) :
      eH (SSet.hoFunctor.map Λ[n + 2, i].ι ≫ f) =
        Λ[n + 2, i].ι ≫ eD f :=
    CategoryTheory.nerveAdjunction.homEquiv_naturality_left _ _
  refine ⟨?_, ?_⟩
  · intro f g h
    apply eD.injective
    apply hb.injective
    change Λ[n + 2, i].ι ≫ eD f = Λ[n + 2, i].ι ≫ eD g
    change SSet.hoFunctor.map Λ[n + 2, i].ι ≫ f =
      SSet.hoFunctor.map Λ[n + 2, i].ι ≫ g at h
    rw [← nat f, ← nat g, h]
  · intro f
    obtain ⟨g, hg⟩ := hb.surjective (eH f)
    change Λ[n + 2, i].ι ≫ g = eH f at hg
    refine ⟨eD.symm g, eH.injective ?_⟩
    change eH (SSet.hoFunctor.map Λ[n + 2, i].ι ≫ eD.symm g) = eH f
    rw [nat, eD.apply_symm_apply, hg]

/-- For an ordinary nerve as target, any given morphism from an arbitrary
quasicategory satisfies the inner-fibration lifting condition. -/
theorem innerFibration_to_ordinaryNerve (C : Type u) [Category.{v} C]
    {X : SSet.{max u v}} [SSet.Quasicategory X]
    (p : X ⟶ CategoryTheory.nerve C) :
    SSet.InnerFibration p := by
  constructor
  intro A B i hi
  obtain @⟨n, k, h₀, hₙ⟩ := hi
  constructor
  intro f g sq
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h₀ hₙ f
  refine ⟨⟨{ l := σ, fac_left := hσ.symm, fac_right := ?_ }⟩⟩
  apply (ordinaryNerve_innerHorn_restriction_bijective C k h₀ hₙ).injective
  change Λ[n + 2, k].ι ≫ (σ ≫ p) = Λ[n + 2, k].ι ≫ g
  rw [← Category.assoc, hσ.symm, sq.w]

/-- In particular, the actual nerve morphism of any ordinary functor is
an inner fibration. No isofibration condition on the functor is needed. -/
theorem ordinaryNerveMap_innerFibration {C D : Type u}
    [Category.{v} C] [Category.{v} D] (F : C ⥤ D) :
    SSet.InnerFibration (CategoryTheory.nerveMap F) :=
  innerFibration_to_ordinaryNerve D (CategoryTheory.nerveMap F)

end LeanFormalizations.Quasicategories
