module

import LeanFormalizations.Quasicategories.InnerHornOrdinaryNerve

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.InnerHornOrdinaryNerveTests

private abbrev h₂ : (Λ[2, 1] : SSet.{0}) ⟶ Δ[2] := Λ[2, 1].ι

-- The actual inner horn inclusion is not an isomorphism of simplicial sets.
private theorem h₂_notIso : ¬ IsIso h₂ := by
  intro h
  have ht : (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex) = ⊤ :=
    (Subfunctor.eq_top_iff_isIso _).mpr h
  let top : (Δ[2] : SSet.{0}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  have hm : top ∈ (Λ[2, 1] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := by
    rw [ht]
    exact Set.mem_univ _
  obtain ⟨j, _, hj⟩ := (SSet.mem_horn_iff_notMem_range top (1 : Fin 3)).mp hm
  exact hj ⟨j, rfl⟩

-- Nevertheless its actual induced map is a strict Cat isomorphism.
example : IsIso (SSet.hoFunctor.map h₂) :=
  hoFunctor_innerHornInclusion_isIso (1 : Fin 3) (by decide) (by decide)

example : ¬ IsIso h₂ := h₂_notIso

-- The chosen restriction is also bijective in a genuine higher dimension.
example :
    Function.Bijective (fun f : Δ[3] ⟶ CategoryTheory.nerve (Fin 4) => Λ[3, 2].ι ≫ f) :=
  ordinaryNerve_innerHorn_restriction_bijective (Fin 4) (2 : Fin 4) (by decide) (by decide)

-- Nonidentity ordinary functor between differing vertex categories.
example : SSet.InnerFibration (CategoryTheory.nerveMap ((Functor.const (Fin 2)).obj (1 : Fin 3))) :=
  ordinaryNerveMap_innerFibration _

-- The source of the theorem need only be a quasicategory, not an ordinary nerve.
example {X : SSet.{0}} [SSet.Quasicategory X] (p : X ⟶ CategoryTheory.nerve (Fin 3)) :
    SSet.InnerFibration p :=
  innerFibration_to_ordinaryNerve (Fin 3) p

-- Raw horn-to-nerve negative: the quasicategory hypothesis cannot be
-- replaced by the mere existence of a map into an ordinary nerve.
private abbrev p₂ : (Λ[2, 1] : SSet.{0}) ⟶ CategoryTheory.nerve (ULift.{0} (Fin 3)) :=
  h₂ ≫ (SSet.stdSimplex.isoNerve.{0} 2).hom

example : ¬ SSet.InnerFibration p₂ := by
  intro hp
  have hl : HasLiftingProperty h₂ p₂ :=
    hp.mem _ (SSet.horn_ι_mem_innerHornInclusions (i := (1 : Fin 3)) (by decide) (by decide))
  let sq : CommSq (𝟙 _) h₂ p₂ (SSet.stdSimplex.isoNerve.{0} 2).hom := ⟨by simp [p₂]⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  have hr : l.l ≫ h₂ = 𝟙 _ := by
    apply (cancel_mono (SSet.stdSimplex.isoNerve.{0} 2).hom).mp
    simpa [p₂, Category.assoc] using l.fac_right
  let : IsIso h₂ := ⟨l.l, l.fac_left, hr⟩
  exact h₂_notIso inferInstance

end LeanFormalizations.Quasicategories.InnerHornOrdinaryNerveTests
