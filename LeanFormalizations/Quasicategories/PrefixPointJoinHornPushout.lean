module

public import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
public import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# The pushout presenting a prefixed point-join horn

A point joined with a horn and the full base glue along the original horn
to give the shifted horn. This is the point case of the join comparison
used in the proof of HTT Lemma 2.1.2.3.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private noncomputable abbrev joinedHornMap {n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (Δ[0] : SSet.{u}) (Λ[n + 1, i] : SSet.{u}) ⟶ Δ[n + 2] :=
  simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (SSet.horn (n + 1) i).ι) ≫
    (prefixPointJoinStdIso (n + 1)).hom

private theorem joinedHornMap_sup_base {n : ℕ} (i : Fin (n + 2)) :
    SSet.Subcomplex.range (joinedHornMap.{u} i) ⊔
      SSet.Subcomplex.range (SSet.stdSimplex.δ (0 : Fin (n + 3))) =
        SSet.horn (n + 2) i.succ := by
  simpa only [prefixPointJoinStdIso_base] using (prefixPointJoinHorn_sup_base.{u} i)

/-- The point-joined horn maps into the shifted horn through its actual join comparison. -/
noncomputable def prefixPointJoinHornToHorn {n : ℕ} (i : Fin (n + 2)) :
    simplicialJoin (Δ[0] : SSet.{u}) (Λ[n + 1, i] : SSet.{u}) ⟶ Λ[n + 2, i.succ] :=
  (SSet.horn (n + 2) i.succ).lift (joinedHornMap i) (joinedHornMap_sup_base i ▸ le_sup_left)

/-- The full base maps into the shifted horn as the face opposite the point. -/
def prefixPointJoinBaseToHorn {n : ℕ} (i : Fin (n + 2)) :
    (Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 2, i.succ] :=
  (SSet.horn (n + 2) i.succ).lift (SSet.stdSimplex.δ (0 : Fin (n + 3)))
    (joinedHornMap_sup_base i ▸ le_sup_right)

@[reassoc]
theorem prefixPointJoinHornToHorn_ι {n : ℕ} (i : Fin (n + 2)) :
    prefixPointJoinHornToHorn.{u} i ≫ (SSet.horn (n + 2) i.succ).ι =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (SSet.horn (n + 1) i).ι) ≫
        (prefixPointJoinStdIso (n + 1)).hom :=
  SSet.Subcomplex.lift_ι _ _

@[reassoc]
theorem prefixPointJoinBaseToHorn_ι {n : ℕ} (i : Fin (n + 2)) :
    prefixPointJoinBaseToHorn.{u} i ≫ (SSet.horn (n + 2) i.succ).ι =
      SSet.stdSimplex.δ (0 : Fin (n + 3)) :=
  SSet.Subcomplex.lift_ι _ _

/-- The shifted horn is the pushout of a prefixed point-join horn and the full
base along the original horn inclusion. -/
theorem prefixPointJoinHorn_isPushout {n : ℕ} (i : Fin (n + 2)) :
    IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) Λ[n + 1, i]) (SSet.horn (n + 1) i).ι
      (prefixPointJoinHornToHorn i) (prefixPointJoinBaseToHorn i) := by
  let f := simplicialJoinInr (Δ[0] : SSet.{u}) Λ[n + 1, i]
  let g := (SSet.horn (n + 1) i).ι
  let a := joinedHornMap.{u} i
  let b := SSet.stdSimplex.{u}.δ (0 : Fin (n + 3))
  have w : CommSq f g a b := by
    constructor
    change f ≫ (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ g) ≫ (prefixPointJoinStdIso (n + 1)).hom) =
      g ≫ b
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      prefixPointJoinStdIso_base]
  have : Mono a := by
    have := simplicialJoin_map_mono (𝟙 (Δ[0] : SSet.{u})) g
    change Mono (simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ g) ≫ (prefixPointJoinStdIso (n + 1)).hom)
    infer_instance
  have : Mono b := by
    change Mono (SSet.stdSimplex.δ (0 : Fin (n + 3)))
    apply (NatTrans.mono_iff_mono_app _).2
    intro d
    apply (mono_iff_injective _).2
    intro x y h
    apply SSet.stdSimplex.objEquiv.injective
    apply (cancel_mono (SimplexCategory.δ (0 : Fin (n + 3)))).1
    exact congrArg SSet.stdSimplex.objEquiv h
  have : Mono (f ≫ a) := by
    rw [w.w]
    infer_instance
  exact SSet.Subcomplex.isPushout_of_range_sup_inf w (joinedHornMap_sup_base i) (by
    rw [w.w]
    exact prefixPointJoinHorn_inf_base.{u} i)

-- At the lowest-dimensional left horn, the three vertices form Λ[2,1]
-- with the two given edges completing the pushout span.
example :
    IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) Λ[1, (0 : Fin 2)]) (SSet.horn 1 (0 : Fin 2)).ι
      (prefixPointJoinHornToHorn (0 : Fin 2)) (prefixPointJoinBaseToHorn (0 : Fin 2)) ∧
    prefixPointJoinBaseToHorn (0 : Fin 2) ≫ (SSet.horn 2 (1 : Fin 3)).ι =
      SSet.stdSimplex.δ (0 : Fin 3) ∧
    prefixPointJoinHornToHorn (0 : Fin 2) ≫ (SSet.horn 2 (1 : Fin 3)).ι =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ (SSet.horn 1 (0 : Fin 2)).ι) ≫
        (prefixPointJoinStdIso 1).hom :=
  ⟨prefixPointJoinHorn_isPushout (0 : Fin 2), prefixPointJoinBaseToHorn_ι (0 : Fin 2),
    prefixPointJoinHornToHorn_ι (0 : Fin 2)⟩

end LeanFormalizations.Quasicategories
