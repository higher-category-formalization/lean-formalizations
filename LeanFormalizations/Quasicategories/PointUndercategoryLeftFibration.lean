module

public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Left horn lifts in a point undercategory

The projection from a point undercategory of a quasicategory is a left
fibration. This is the vertex case of HTT Corollary 2.1.2.2.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The point undercategory of a quasicategory projects by a left fibration. -/
theorem leftFibrations_joinExtensionsProjection_point {C : SSet.{u}} [SSet.Quasicategory C]
    (p : (Δ[0] : SSet.{u}) ⟶ C) : leftFibrations (joinExtensionsProjection p) := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  let J := simplicialJoinUnderLeft (Δ[0] : SSet.{u})
  let adj := simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})
  let P := Under.mk p
  let eHorn := adj.homEquiv (Λ[n + 1, i] : SSet.{u}) P
  let a := eHorn.symm f
  have ha : simplicialJoinInr (Δ[0] : SSet.{u}) Λ[n + 1, i] ≫ a.right =
      f ≫ joinExtensionsProjection p := by
    have h := simplicialJoinUnderLeft_homEquiv_projection a
    change eHorn a ≫ joinExtensionsProjection p = _ at h
    rw [show eHorn a = f from eHorn.apply_symm_apply f] at h
    exact h.symm
  let po := prefixPointJoinHorn_isPushout.{u} i
  let agree := ha.trans sq.w
  let k := po.desc a.right g agree
  have hi' : i.succ < Fin.last (n + 2) := by
    simpa only [Fin.succ_last] using Fin.succ_lt_succ_iff.mpr hi
  obtain ⟨l, hl⟩ := SSet.Quasicategory.hornFilling (S := C) (Fin.succ_pos i) hi' k
  let t := (prefixPointJoinStdIso.{u} (n + 1)).hom ≫ l
  have htHorn :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn (n + 1) i).ι) ≫ t =
        a.right := by
    change _ ≫ ((prefixPointJoinStdIso (n + 1)).hom ≫ l) = _
    rw [← Category.assoc, ← prefixPointJoinHornToHorn_ι, Category.assoc, ← hl]
    exact po.inl_desc _ _ agree
  have htBase : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n + 1] ≫ t = g := by
    change _ ≫ ((prefixPointJoinStdIso (n + 1)).hom ≫ l) = _
    rw [← Category.assoc, prefixPointJoinStdIso_base, ← prefixPointJoinBaseToHorn_ι i,
      Category.assoc, ← hl]
    exact po.inr_desc _ _ agree
  have htPoint : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[n + 1] ≫ t = p := by
    have hn := simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{u})) (SSet.horn (n + 1) i).ι
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, htHorn]
    exact Under.w a
  let b : J.obj (Δ[n + 1] : SSet.{u}) ⟶ P := Under.homMk t htPoint
  have hb : J.map (SSet.horn (n + 1) i).ι ≫ b = a := Under.UnderMorphism.ext htHorn
  refine CommSq.HasLift.mk' ⟨(adj.homEquiv (Δ[n + 1] : SSet.{u}) P) b, ?_, ?_⟩
  · have h := adj.homEquiv_naturality_left (SSet.horn (n + 1) i).ι b
    exact h.symm.trans ((congrArg (fun v ↦ eHorn v) hb).trans (eHorn.apply_symm_apply f))
  · exact (simplicialJoinUnderLeft_homEquiv_projection b).trans htBase

/-- A point undercategory of a quasicategory is a quasicategory. -/
theorem quasicategory_joinExtensions_point {C : SSet.{u}} [SSet.Quasicategory C]
    (p : (Δ[0] : SSet.{u}) ⟶ C) : SSet.Quasicategory (joinExtensions p) := by
  have : SSet.InnerFibration (joinExtensionsProjection p) :=
    ⟨leftFibrations_le_innerFibrations _ (leftFibrations_joinExtensionsProjection_point p)⟩
  exact SSet.quasicategory_of_innerFibration (joinExtensionsProjection p)

-- A left horn over the nonconstant walking arrow has a lift.
example :
    let r := (prefixPointJoinStdIso.{u} 1).hom ≫ SSet.stdSimplex.σ (0 : Fin 2)
    let p := simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ r
    ∃ f : (Λ[1, (0 : Fin 2)] : SSet.{u}) ⟶ joinExtensions p,
      ∃ sq : CommSq f (SSet.horn 1 (0 : Fin 2)).ι (joinExtensionsProjection p) (𝟙 Δ[1]),
        sq.HasLift := by
  let r := (prefixPointJoinStdIso.{u} 1).hom ≫ SSet.stdSimplex.σ (0 : Fin 2)
  let p := simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ r
  let b : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[1] ⟶ Under.mk p :=
    Under.homMk r rfl
  let l : (Δ[1] : SSet.{u}) ⟶ joinExtensions p :=
    (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv Δ[1] (Under.mk p) b
  have hr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ r = 𝟙 Δ[1] := by
    dsimp only [r]
    rw [← Category.assoc, prefixPointJoinStdIso_base]
    change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) ≫
      SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 Δ[1]
    rw [← Functor.map_comp, show SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      𝟙 ⦋1⦌ from SimplexCategory.δ_comp_σ_self]
    exact SSet.stdSimplex.map_id ⦋1⦌
  have hl : l ≫ joinExtensionsProjection p = 𝟙 Δ[1] :=
    (simplicialJoinUnderLeft_homEquiv_projection b).trans hr
  have : SSet.Quasicategory (Δ[1] : SSet.{u}) := by
    let e := SSet.stdSimplex.isoNerve.{u} 1
    constructor
    intro n j f h0 hn
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hn (f ≫ e.hom)
    exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩
  let i := (SSet.horn 1 (0 : Fin 2)).ι
  have sq : CommSq (i ≫ l) i (joinExtensionsProjection p) (𝟙 Δ[1]) :=
    ⟨by rw [Category.assoc, hl]⟩
  have h : HasLiftingProperty i (joinExtensionsProjection p) :=
    leftFibrations_joinExtensionsProjection_point p i (leftHornInclusions.intro (0 : Fin 2) (by decide))
  exact ⟨i ≫ l, sq, h.sq_hasLift sq⟩

end LeanFormalizations.Quasicategories
