module

public import LeanFormalizations.Quasicategories.EnrichedJoinExtension
public import LeanFormalizations.Quasicategories.SimplicialJoinRecognition
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
public import Mathlib.Order.Interval.Set.OrdConnected
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Mixed simplices of the simplicial nerve

In the nerve comparison for joins (HTT §1.2.8, p. 41), a mixed simplex
has two prescribed restrictions to consecutive blocks. The inclusions of
their thickenings are fully faithful because every path between objects in
one block stays in that block. Since no path goes from right to left, the
two-block extension theorem gives existence and uniqueness before taking
the nerve.
-/

public section

open CategoryTheory EnrichedCategory Limits Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

open SSet SimplicialThickening AugmentedSimplexCategory

noncomputable section

/-- A convex order embedding induces isomorphisms on all mapping simplicial
sets of the thickenings. Taking inverse images of paths supplies the inverse. -/
theorem isIso_simplicialThickening_map {J K : Type v} [LinearOrder J] [LinearOrder K]
    (f : J →o K) (hf : StrictMono f) (hc : Set.OrdConnected (Set.range f))
    (x y : SimplicialThickening J) : IsIso ((SimplicialThickening.functor f).map x y) := by
  let g : Path (f x.as) (f y.as) ⥤ Path x.as y.as :=
    { obj := fun p ↦
        ⟨f ⁻¹' p.I, p.left, p.right, fun _ h ↦ hf.le_iff_le.mp (p.left_le _ h),
          fun _ h ↦ hf.le_iff_le.mp (p.le_right _ h)⟩
      map := fun h ↦ ⟨⟨⟨Set.preimage_mono h.1.1.1⟩⟩⟩ }
  change IsIso (nerveMap (functorMap f x y))
  refine ⟨⟨nerveMap g, ?_, ?_⟩⟩
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    exact nerve.ext_of_isThin (C := Path x.as y.as)
      (funext fun t ↦ Path.ext (Set.preimage_image_eq (p.obj t).I hf.injective))
  · apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro p
    refine nerve.ext_of_isThin (C := Path (f x.as) (f y.as)) (funext fun t ↦ ?_)
    refine Path.ext (Set.image_preimage_eq_of_subset ?_)
    intro z hz
    exact hc.out ⟨x.as, rfl⟩ ⟨y.as, rfl⟩
      ⟨(p.obj t).left_le z hz, (p.obj t).le_right z hz⟩

private theorem extendAcrossCut {J K L : Type v} [LinearOrder J] [LinearOrder K] [LinearOrder L]
    (f : J →o L) (g : K →o L) (hf : StrictMono f) (hg : StrictMono g)
    (lt : ∀ x y, f x < g y) (cover : ∀ z, z ∈ Set.range f ∨ z ∈ Set.range g)
    {E : Type u} [EnrichedCategory SSet.{v} E]
    (F : EnrichedFunctor SSet (SimplicialThickening J) E)
    (G : EnrichedFunctor SSet (SimplicialThickening K) E)
    (forward : ∀ x y, IsTerminal (F.obj x ⟶[SSet.{v}] G.obj y)) :
    ∃! H : EnrichedFunctor SSet (SimplicialThickening L) E,
      (SimplicialThickening.functor f).comp SSet H = F ∧
      (SimplicialThickening.functor g).comp SSet H = G := by
  have cf : Set.OrdConnected (Set.range f) := by
    constructor
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z hz
    rcases cover z with h | ⟨t, rfl⟩
    · exact h
    · exact ((lt y t).not_ge hz.2).elim
  have cg : Set.OrdConnected (Set.range g) := by
    constructor
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z hz
    rcases cover z with ⟨t, rfl⟩ | h
    · exact ((lt t x).not_ge hz.1).elim
    · exact h
  refine existsUnique_enrichedExtension _ _ ?_ (isIso_simplicialThickening_map f hf cf)
    (isIso_simplicialThickening_map g hg cg) ?_ F G forward
  · constructor
    · rintro (x | x) (y | y) h
      · exact congrArg (fun z ↦ Sum.inl (SimplicialThickening.mk z))
          (hf.injective (congrArg SimplicialThickening.as h))
      · exact ((lt x.as y.as).ne (congrArg SimplicialThickening.as h)).elim
      · exact ((lt y.as x.as).ne' (congrArg SimplicialThickening.as h)).elim
      · exact congrArg (fun z ↦ Sum.inr (SimplicialThickening.mk z))
          (hg.injective (congrArg SimplicialThickening.as h))
    · rintro ⟨z⟩
      rcases cover z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨.inl ⟨x⟩, rfl⟩
      · exact ⟨.inr ⟨y⟩, rfl⟩
  · intro y x
    apply SSet.isInitialOfNotNonempty
    rintro ⟨p⟩
    exact (lt x.as y.as).not_ge (Path.le (p.obj 0))

/-- Two diagrams with terminal forward homs between their images extend
uniquely over the actual thickening of the ordered sum. The restrictions
use the ordinal inclusions appearing in the nerve's simplex operators. -/
theorem existsUnique_simplicialThickening_extension {p q : ℕ}
    {E : Type u} [EnrichedCategory SSet.{v} E]
    (F : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (p + 1)))) E)
    (G : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (q + 1)))) E)
    (forward : ∀ x y, IsTerminal (F.obj x ⟶[SSet.{v}] G.obj y)) :
    ∃! H : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (p + q + 1 + 1)))) E,
      (SimplicialThickening.functor (inl' ⦋p⦌ ⦋q⦌).toOrderHom.uliftMap).comp SSet H = F ∧
      (SimplicialThickening.functor (inr' ⦋p⦌ ⦋q⦌).toOrderHom.uliftMap).comp SSet H = G := by
  have hl (x : Fin (p + 1)) : ((inl' ⦋p⦌ ⦋q⦌).toOrderHom x).val = x.val :=
    congrArg Fin.val (inl'_eval _ _ x)
  have hr (y : Fin (q + 1)) : ((inr' ⦋p⦌ ⦋q⦌).toOrderHom y).val = p + 1 + y.val :=
    congrArg Fin.val (inr'_eval _ _ y)
  refine extendAcrossCut _ _ ?_ ?_ ?_ ?_ F G forward
  · rintro ⟨x⟩ ⟨y⟩ h
    change ((inl' ⦋p⦌ ⦋q⦌).toOrderHom x).val < ((inl' ⦋p⦌ ⦋q⦌).toOrderHom y).val
    rw [hl, hl]
    exact h
  · rintro ⟨x⟩ ⟨y⟩ h
    change ((inr' ⦋p⦌ ⦋q⦌).toOrderHom x).val < ((inr' ⦋p⦌ ⦋q⦌).toOrderHom y).val
    rw [hr, hr]
    exact Nat.add_lt_add_left h _
  · rintro ⟨x⟩ ⟨y⟩
    change ((inl' ⦋p⦌ ⦋q⦌).toOrderHom x).val < ((inr' ⦋p⦌ ⦋q⦌).toOrderHom y).val
    rw [hl, hr]
    exact lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)
  · rintro ⟨z⟩
    rcases block_cases ⦋p⦌ ⦋q⦌ z with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact Or.inl ⟨⟨x⟩, congrArg ULift.up hx⟩
    · exact Or.inr ⟨⟨y⟩, congrArg ULift.up hy⟩

/-- In the simplicial nerve, every pair of simplices in the two source
categories has a unique mixed extension if the forward homs between the
two images are terminal. No Kan condition is required. -/
theorem uniqueMixedSimplices_simplicialNerve {C D E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [SimplicialCategory C] [SimplicialCategory D] [SimplicialCategory E]
    (i : EnrichedFunctor SSet C E) (j : EnrichedFunctor SSet D E)
    (forward : ∀ x y, IsTerminal (i.obj x ⟶[SSet.{v}] j.obj y)) :
    UniqueMixedSimplices (SimplicialNerve.map i) (SimplicialNerve.map j) := by
  intro p q x y
  let F : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (p + 1)))) C :=
    SSet.yonedaEquiv x
  let G : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (q + 1)))) D :=
    SSet.yonedaEquiv y
  obtain ⟨H, ⟨hl, hr⟩, hu⟩ :=
    existsUnique_simplicialThickening_extension (F.comp SSet i) (G.comp SSet j)
      (fun a b ↦ forward (F.obj a) (G.obj b))
  let h : (SimplicialNerve E) _⦋p + q + 1⦌ := H
  refine ⟨SSet.yonedaEquiv.symm h, ⟨?_, ?_⟩, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact hl
  · apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact hr
  · rintro t ⟨htl, htr⟩
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply hu
    have h₁ := congrArg SSet.yonedaEquiv htl
    have h₂ := congrArg SSet.yonedaEquiv htr
    rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at h₁ h₂
    exact ⟨h₁, h₂⟩


end

end LeanFormalizations.Quasicategories
