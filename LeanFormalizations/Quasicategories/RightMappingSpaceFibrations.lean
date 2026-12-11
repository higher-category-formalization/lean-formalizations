module

public import LeanFormalizations.Quasicategories.MappingSpacesKan

import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase

/-!
# Fibrations of right mapping simplicial sets

An inner fibration induces a right fibration on the actual right mapping
simplicial sets. Appending the target point and gluing on the constant source
simplex converts each positive-index horn to an inner horn over the
prescribed base simplex. When the base is a quasicategory, its right mapping
simplicial sets are Kan, so the induced map is a Kan fibration
(HTT Lemma 2.4.4.1).
-/

public section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- An inner fibration induces a right fibration on right mapping simplicial sets. -/
theorem rightFibrations_rightMappingSpaceMap {X Y : SSet.{u}} (p : X ⟶ Y) [InnerFibration p]
    (x y : X _⦋0⦌) : rightFibrations (rightMappingSpaceMap p x y) := by
  rintro A B j @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let H := (Λ[n + 1, i] : SSet.{u})
  let D := (Δ[n + 1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let ι : H ⟶ D := (horn (n + 1) i).ι
  let J := simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P)
  let e := simplicialJoinStdIso.{u} (n + 1) 0
  let a := suffixPointJoinHornToHorn.{u} i
  let b := suffixPointJoinBaseToHorn.{u} i
  let k := (horn (n + 2) i.castSucc).ι
  let pushout := suffixPointJoinHorn_isPushout.{u} i
  let x' := p.app (op ⦋0⦌) x
  let y' := p.app (op ⦋0⦌) y
  let fJ := rightMappingSpaceHomEquiv H x y f
  let gJ := rightMappingSpaceHomEquiv D x' y' g
  have agree : simplicialJoinInl H P ≫ fJ.val = ι ≫ (SSet.const x : D ⟶ _) :=
    fJ.property.1.trans (SSet.comp_const ι x).symm
  let s := pushout.desc fJ.val (SSet.const x) agree
  let t := e.inv ≫ gJ.val
  have hj : a ≫ k = J ≫ e.hom := suffixPointJoinHornToHorn_ι i
  have hb : b ≫ k = simplicialJoinInl D P ≫ e.hom :=
    (suffixPointJoinBaseToHorn_ι i).trans (suffixPointJoinStdIso_base (n + 1)).symm
  have hmap : fJ.val ≫ p = J ≫ gJ.val := by
    have h := congrArg (fun m ↦ (rightMappingSpaceHomEquiv H x' y' m).val) sq.w
    rw [rightMappingSpaceMap_homEquiv, rightMappingSpaceHomEquiv_naturality] at h
    exact h
  have rel : CommSq s k p t := ⟨by
    apply pushout.hom_ext
    · rw [← Category.assoc a, pushout.inl_desc, hmap, ← Category.assoc a, hj]
      simp [t]
    · rw [← Category.assoc b, pushout.inr_desc, ← Category.assoc b, hb, SSet.const_comp]
      simpa [t] using gJ.property.1.symm⟩
  have hi₀ : 0 < i.castSucc := Fin.lt_def.mpr (Fin.lt_def.mp hi)
  have hLift := mem_innerFibrations p _ (.intro i.castSucc hi₀ i.castSucc_lt_last)
  obtain ⟨lift⟩ := (hLift.sq_hasLift rel).exists_lift
  let l := e.hom ≫ lift.l
  have hBase : simplicialJoinInl D P ≫ l = SSet.const x := by
    rw [← Category.assoc, ← hb, Category.assoc, lift.fac_left]
    exact pushout.inr_desc _ _ _
  have hJoin : J ≫ l = fJ.val := by
    rw [← Category.assoc, ← hj, Category.assoc, lift.fac_left]
    exact pushout.inl_desc _ _ _
  have hTarget : simplicialJoinInr D P ≫ l = SSet.const y := by
    have h := simplicialJoinInr_naturality ι (𝟙 P)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, hJoin]
    exact fJ.property.2
  have hDown : l ≫ p = gJ.val := by
    simp [l, lift.fac_right, t]
  let lJ : { m : simplicialJoin D P ⟶ _ //
      simplicialJoinInl D P ≫ m = SSet.const x ∧ simplicialJoinInr D P ≫ m = SSet.const y } :=
    ⟨l, hBase, hTarget⟩
  let h := (rightMappingSpaceHomEquiv D x y).symm lJ
  have hh : rightMappingSpaceHomEquiv D x y h = lJ := Equiv.apply_symm_apply _ _
  refine CommSq.HasLift.mk' ⟨h, ?_, ?_⟩
  · apply (rightMappingSpaceHomEquiv H x y).injective
    apply Subtype.ext
    rw [rightMappingSpaceHomEquiv_naturality, hh]
    exact hJoin
  · apply (rightMappingSpaceHomEquiv D x' y').injective
    apply Subtype.ext
    rw [rightMappingSpaceMap_homEquiv, hh]
    exact hDown

/-- An inner fibration over a quasicategory induces a Kan fibration on right mapping
simplicial sets (HTT Lemma 2.4.4.1). -/
theorem fibration_rightMappingSpaceMap {X Y : SSet.{u}} [Y.Quasicategory] (p : X ⟶ Y)
    [InnerFibration p] (x y : X _⦋0⦌) : Fibration (rightMappingSpaceMap p x y) := by
  let : (rightMappingSpace (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y)).KanComplex :=
    rightMappingSpace_kanComplex _ _
  exact fibration_of_rightFibrations_of_kanComplex _ (rightFibrations_rightMappingSpaceMap p x y)

end LeanFormalizations.Quasicategories
