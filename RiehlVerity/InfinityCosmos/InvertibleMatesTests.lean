module

import RiehlVerity.InfinityCosmos.InvertibleMates

/-! Exercise the actual right adjoints on both sides, including a choice
made independently of the construction in the proof of invariance. -/

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InvertibleMatesTests

open InfinityCosmos.InvertibleMates

variable {M : Type u} [Bicategory.{w,v} M] {A A' B B' : M}
  {f : B ⟶ A} {f' : B' ⟶ A'} {k : B ⟶ B'} {h : A ⟶ A'}
  {l : B' ⟶ B} {j : A' ⟶ A}
  (η : 𝟙 B ≅ k ≫ l) (ε : l ≫ k ≅ 𝟙 B')
  (η' : 𝟙 A ≅ h ≫ j) (ε' : j ≫ h ≅ 𝟙 A')
  (e : k ≫ f' ≅ f ≫ h)

include η ε η' ε' e in
theorem forward [Bicategory.IsLeftAdjoint f] :
    ∃ (r' : A' ⟶ B') (b : Bicategory.Adjunction f' r'),
      IsIso (Bicategory.mateEquiv (Bicategory.Adjunction.ofIsLeftAdjoint f) b e.hom) := by
  obtain ⟨iff, H⟩ := invariant η ε η' ε' e
  have := iff.mp inferInstance
  exact ⟨_, Bicategory.Adjunction.ofIsLeftAdjoint f', H _ _⟩

include η ε η' ε' e in
theorem backward [Bicategory.IsLeftAdjoint f'] :
    ∃ (r : A ⟶ B) (a : Bicategory.Adjunction f r),
      IsIso (Bicategory.mateEquiv a (Bicategory.Adjunction.ofIsLeftAdjoint f') e.hom) := by
  obtain ⟨iff, H⟩ := invariant η ε η' ε' e
  have := iff.mpr inferInstance
  exact ⟨_, Bicategory.Adjunction.ofIsLeftAdjoint f, H _ _⟩

theorem reflect (c : Bicategory.Equivalence B A) (d : Bicategory.Equivalence B' A')
    (α : k ≫ d.hom ⟶ c.hom ≫ h) (H : IsIso (Bicategory.mateEquiv c.adj d.adj α)) :
    IsIso α := by
  have : IsIso c.adj.unit := Iso.isIso_hom c.unit
  have : IsIso c.adj.counit := Iso.isIso_hom c.counit
  have : IsIso d.adj.unit := Iso.isIso_hom d.unit
  have : IsIso d.adj.counit := Iso.isIso_hom d.counit
  exact (vertical c.adj d.adj α).mp H

theorem sameCounit {r : A ⟶ B} (a : Bicategory.Adjunction f r) :
    Bicategory.mateEquiv (g := r) (h := 𝟙 A) (Bicategory.Adjunction.id A) a
      (Bicategory.mateEquiv (g := f) (h := 𝟙 A) a (Bicategory.Adjunction.id A)
        (𝟙 (f ≫ 𝟙 A))) = 𝟙 (𝟙 A ≫ r) := by
  rw [counit_of_identity, identity_of_counit]

theorem failure :
    ∃ (I : Cat.{0,0}) (F G : I ⟶ I) (b : Bicategory.Adjunction F G)
      (φ : 𝟙 I ≫ F ⟶ 𝟙 I ≫ F),
      IsIso φ ∧ ¬ IsIso (Bicategory.mateEquiv (g := 𝟙 I) (h := F)
        (Bicategory.Adjunction.id I) b φ) := by
  obtain ⟨I, F, G, b, H⟩ := identity_counterexample
  exact ⟨I, F, G, b, 𝟙 _, inferInstance, H⟩

end LeanFormalizations.InvertibleMatesTests
