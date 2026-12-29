module

import RiehlVerity.InfinityCosmos.AdjunctionComponentUniversality
import RiehlVerity.InfinityCosmos.CommaClassification
import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives

open CategoryTheory CategoryTheory.Limits Bicategory SimplicialCategory SSet

universe v u

namespace LeanFormalizations.AdjunctionComponentUniversalityTests

open InfinityCosmos HomotopyTwoCategory AdjunctionComponentUniversality

variable {M : Type u} [Category.{v} M] [SimplicialCategory M] {T A B : M}
    (K : InfinityCosmos M) (hT : IsTerminal T) (f : B ⟶ A) (u : A ⟶ B)
    (a : T ⟶ A) (b : T ⟶ B) (adj : Bicategory.Adjunction (ofHom f) (ofHom u))

/-- Compare the exact cell in a fixed hom set, with the identity leg restored. -/
theorem exactCounit :
    ∃ z : CommaMap K f a (ofHom a ≫ ofHom u) (𝟙 (of T)),
      commaPastedCell K f a _ _ z = counitAt f a adj ≫ (λ_ (ofHom a)).inv ∧
      Nonempty (Bicategory.Adjunction (ofHom (hT.from (comma K f a))) z.hom) := by
  obtain ⟨z, hp, hq, hz, H⟩ := terminal_counit K hT f a adj
  refine ⟨⟨z, hp, hq⟩, (Arrow.mk_inj _ _).mp ?_, H⟩
  erw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom,
    Strict.leftUnitor_eqToIso, eqToIso.inv, Arrow.arrow_mk_comp_eqToHom]
  exact hz

theorem exactUnit :
    ∃ z : CommaMap K b u (𝟙 (of T)) (ofHom b ≫ ofHom f),
      commaPastedCell K b u _ _ z = (λ_ (ofHom b)).hom ≫ unitAt u b adj ∧
      Nonempty (Bicategory.Adjunction z.hom (ofHom (hT.from (comma K b u)))) := by
  obtain ⟨z, hp, hq, hz, H⟩ := initial_unit K hT u b adj
  refine ⟨⟨z, hp, hq⟩, (Arrow.mk_inj _ _).mp ?_, H⟩
  erw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom,
    Strict.leftUnitor_eqToIso, eqToIso.hom, Arrow.arrow_mk_eqToHom_comp]
  exact hz

variable [Quasicategory (sHom A A)] [Quasicategory (sHom B B)]

local notation "J" => jointAdjunctionRepresentatives (ofHom f) (ofHom u)
local notation "E" => jointAdjunctionComponentsEquiv (ofHom f) (ofHom u)

/-- Both universal objects come from the same joint component. -/
theorem joint (c : π₀ (J : SSet.{v})) :
    ∃ (z : CommaMap K f a (ofHom a ≫ ofHom u) (𝟙 (of T)))
      (w : CommaMap K b u (𝟙 (of T)) (ofHom b ≫ ofHom f)),
      commaPastedCell K f a _ _ z = counitAt f a (E c) ≫ (λ_ (ofHom a)).inv ∧
      commaPastedCell K b u _ _ w = (λ_ (ofHom b)).hom ≫ unitAt u b (E c) ∧
      Nonempty (Bicategory.Adjunction (ofHom (hT.from (comma K f a))) z.hom) ∧
      Nonempty (Bicategory.Adjunction w.hom (ofHom (hT.from (comma K b u)))) := by
  obtain ⟨z, hz, ht⟩ := exactCounit K hT f u a (E c)
  obtain ⟨w, hw, hi⟩ := exactUnit K hT f u b (E c)
  exact ⟨z, w, hz, hw, ht, hi⟩

end LeanFormalizations.AdjunctionComponentUniversalityTests
