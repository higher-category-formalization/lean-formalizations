module

public import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Limits
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories.Cisinski3416

open LeanFormalizations.Quasicategories

private theorem joinedPathLeft {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y) :
    simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y) =
      simplicialJoinBifunctor.map (k ×ₘ j) := by
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map
    (CategoryTheory.Prod.hom_ext (Category.id_comp _) (Category.comp_id _))

private theorem joinedPathRight {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y) :
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫
      simplicialJoinBifunctor.map (𝟙 X ×ₘ j) =
      simplicialJoinBifunctor.map (k ×ₘ j) := by
  rw [← CategoryTheory.Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map
    (CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.id_comp _))

/-- All four literal sides of the join square are monomorphisms. -/
theorem joinSquare_monos {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] :
    Mono (simplicialJoinBifunctor.map (𝟙 A ×ₘ j)) ∧
      Mono (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)) ∧
      Mono (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)) ∧
      Mono (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) :=
  ⟨simplicialJoin_map_mono _ _, simplicialJoin_map_mono _ _,
    simplicialJoin_map_mono _ _, simplicialJoin_map_mono _ _⟩

/-- Cisinski 3.4.16: the literal join square of arbitrary monomorphisms is Cartesian. -/
theorem joinSquare_isPullback {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] :
    IsPullback (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y))
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) := by
  let f := simplicialJoinBifunctor.map (𝟙 A ×ₘ j)
  let g := simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)
  let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)
  let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ j)
  let c := simplicialJoinBifunctor.map (k ×ₘ j)
  have h₁ : f ≫ a = c := joinedPathLeft k j
  have h₂ : g ≫ b = c := joinedPathRight k j
  have : Mono f := simplicialJoin_map_mono (𝟙 A) j
  have : Mono a := simplicialJoin_map_mono k (𝟙 Y)
  have : Mono b := simplicialJoin_map_mono (𝟙 X) j
  have hRange : SSet.Subcomplex.range a ⊓ SSet.Subcomplex.range b =
      SSet.Subcomplex.range c := simplicialJoin_range_inf k j
  change IsPullback f g a b
  apply IsPullback.of_forall_isPullback_app
  intro d
  apply (Types.isPullback_iff (f.app d) (a.app d) (g.app d) (b.app d)).2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [NatTrans.comp_app] using NatTrans.congr_app (h₁.trans h₂.symm) d
  · intro x y hxy
    exact (injective_of_mono (f.app d)) hxy.1
  · intro x y hxy
    have hz : a.app d x ∈ (SSet.Subcomplex.range a ⊓ SSet.Subcomplex.range b).obj d := by
      change a.app d x ∈ Set.range (a.app d) ∧ a.app d x ∈ Set.range (b.app d)
      exact ⟨⟨x, rfl⟩, ⟨y, hxy.symm⟩⟩
    rw [hRange] at hz
    change a.app d x ∈ Set.range (c.app d) at hz
    obtain ⟨z, hz⟩ := hz
    have h₁d : f.app d ≫ a.app d = c.app d := by
      simpa only [NatTrans.comp_app] using NatTrans.congr_app h₁ d
    have h₂d : g.app d ≫ b.app d = c.app d := by
      simpa only [NatTrans.comp_app] using NatTrans.congr_app h₂ d
    have ha := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h₁d z
    have hb := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h₂d z
    change a.app d (f.app d z) = c.app d z at ha
    change b.app d (g.app d z) = c.app d z at hb
    exact ⟨z, (injective_of_mono (a.app d)) (ha.trans hz),
      (injective_of_mono (b.app d)) (hb.trans (hz.trans hxy))⟩

/-- The actual union of the two joined images is their pushout along the
common corner, including for arbitrary monomorphisms rather than only
chosen inclusions of subcomplexes. -/
theorem joinSquare_union_isPushout {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] :
    let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)
    let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ j)
    let Q := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
    IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
      (Q.lift a le_sup_left) (Q.lift b le_sup_right) := by
  dsimp only
  let f := simplicialJoinBifunctor.map (𝟙 A ×ₘ j)
  let g := simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)
  let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)
  let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ j)
  let Q := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
  have h₁ : f ≫ a = simplicialJoinBifunctor.map (k ×ₘ j) := joinedPathLeft k j
  have h₂ : g ≫ b = simplicialJoinBifunctor.map (k ×ₘ j) := joinedPathRight k j
  have : Mono a := simplicialJoin_map_mono k (𝟙 Y)
  have : Mono b := simplicialJoin_map_mono (𝟙 X) j
  have : Mono (f ≫ a) := by
    rw [h₁]
    exact simplicialJoin_map_mono k j
  change IsPushout f g (Q.lift a le_sup_left) (Q.lift b le_sup_right)
  apply SSet.Subcomplex.isPushout_of_range_sup_inf
    (w := (⟨h₁.trans h₂.symm⟩ : CommSq f g a b)) (hsup := rfl)
  rw [h₁]
  exact simplicialJoin_range_inf k j

/-- The canonical comparison from the chosen pushout of the two sides to
the ambient join is exactly the monomorphism asserted for the union. -/
theorem joinSquare_pushout_desc_mono {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] :
    Mono (pushout.desc (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y))
      (simplicialJoinBifunctor.map (𝟙 X ×ₘ j))
      (joinSquare_isPullback k j).w) := by
  exact mono_of_isPushout_join k j (IsPushout.of_hasPushout _ _) (by simp) (by simp)

end LeanFormalizations.Quasicategories.Cisinski3416
