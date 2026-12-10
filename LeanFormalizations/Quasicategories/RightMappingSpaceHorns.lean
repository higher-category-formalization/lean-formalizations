module

public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import LeanFormalizations.Quasicategories.SuffixPointJoinHornPushout
public import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Right horns in right mapping simplicial sets

Append the target point to a right horn and glue on the source simplex
by the appended-point pushout. The resulting horn is inner in the
ambient quasicategory. Its filler retains both endpoint restrictions
and gives a filler in the right mapping simplicial set. See Lurie,
*Higher Topos Theory*, §1.2.2, and Cnossen, *Stable Homotopy Theory
and Higher Algebra*, Definition 1.7.1 and Lemma 4.1.7.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A right mapping simplicial set in a quasicategory fills every horn with positive index. -/
theorem rightMappingSpace_rightHornFilling {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌)
    {n : ℕ} {i : Fin (n + 2)} (hi : 0 < i)
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ rightMappingSpace x y) :
    ∃ g : (Δ[n + 1] : SSet.{u}) ⟶ rightMappingSpace x y,
      (SSet.horn (n + 1) i).ι ≫ g = f := by
  let H := (Λ[n + 1, i] : SSet.{u})
  let D := (Δ[n + 1] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let ι : H ⟶ D := (SSet.horn (n + 1) i).ι
  let J := simplicialJoinBifunctor.map (ι ×ₘ 𝟙 P)
  let e := simplicialJoinStdIso.{u} (n + 1) 0
  let p := suffixPointJoinHorn_isPushout.{u} i
  let fJ := rightMappingSpaceHomEquiv H x y f
  have agree : simplicialJoinInl H P ≫ fJ.val = ι ≫ (SSet.const x : D ⟶ X) :=
    fJ.property.1.trans (SSet.comp_const ι x).symm
  let s := p.desc fJ.val (SSet.const x) agree
  have h0 : 0 < i.castSucc := Fin.lt_def.mpr (Fin.lt_def.mp hi)
  obtain ⟨fill, hfill⟩ := SSet.Quasicategory.hornFilling h0 i.castSucc_lt_last s
  have baseFill : simplicialJoinInl D P ≫ (e.hom ≫ fill) = SSet.const x := by
    rw [← Category.assoc, suffixPointJoinStdIso_base, ← suffixPointJoinBaseToHorn_ι i,
      Category.assoc, ← hfill]
    exact p.inr_desc _ _ _
  have joinFill : J ≫ (e.hom ≫ fill) = fJ.val := by
    rw [← Category.assoc]
    change (_ ≫ _) ≫ fill = _
    rw [← suffixPointJoinHornToHorn_ι i, Category.assoc, ← hfill]
    exact p.inl_desc _ _ _
  have targetFill : simplicialJoinInr D P ≫ (e.hom ≫ fill) = SSet.const y := by
    have h := simplicialJoinInr_naturality ι (𝟙 P)
    rw [Category.id_comp] at h
    rw [← h, Category.assoc, joinFill]
    exact fJ.property.2
  let gJ : { k : simplicialJoin D P ⟶ X //
      simplicialJoinInl D P ≫ k = SSet.const x ∧ simplicialJoinInr D P ≫ k = SSet.const y } :=
    ⟨e.hom ≫ fill, baseFill, targetFill⟩
  let g := (rightMappingSpaceHomEquiv D x y).symm gJ
  refine ⟨g, (rightMappingSpaceHomEquiv H x y).injective (Subtype.ext ?_)⟩
  rw [rightMappingSpaceHomEquiv_naturality]
  change J ≫ (rightMappingSpaceHomEquiv D x y g).val = fJ.val
  rw [(rightMappingSpaceHomEquiv D x y).apply_symm_apply gJ]
  exact joinFill

/-- The right mapping simplicial set of a quasicategory is a quasicategory. -/
instance rightMappingSpaceQuasicategory {X : SSet.{u}} [X.Quasicategory]
    (x y : X _⦋0⦌) : (rightMappingSpace x y).Quasicategory where
  hornFilling' _ _ f hi _ := by
    obtain ⟨g, hg⟩ := rightMappingSpace_rightHornFilling x y hi f
    exact ⟨g, hg.symm⟩

end LeanFormalizations.Quasicategories
