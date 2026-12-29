module

import LeanFormalizations.Quasicategories.RightFibrationPullbackFunctor
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.RightFibrationPullbackFunctorTests

open scoped SectionEnrichedSlice

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev D := (Δ[0] : SSet.{0})
private abbrev pt (X : SSet.{0}) : Over D := Over.mk (SSet.stdSimplex.isTerminalObj₀.from X)
private abbrev t : I ⟶ D := SSet.stdSimplex.isTerminalObj₀.from I
private abbrev A := pt I
private abbrev B := pt (I ⊗ I)
private abbrev C := pt ((I ⊗ I) ⊗ I)

-- The first family sends (x,k) to (x,k); the next sends ((x,k),l) to ((x,k),l).
-- Thus neither parameter can be dropped or exchanged. Pull back to the walking edge.
private def pairUp (X : SSet.{0}) : I ⟶ sectionSpace (pt (X ⊗ I)).hom (pt X).hom :=
  (sectionSpaceHomEquiv _ _ I).symm ⟨𝟙 _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private abbrev r := SectionEnrichedSlice.pullbackFunctor t

example : (sectionSpaceHomEquiv _ _ (I ⊗ I)
    (((pairUp I ≫ r.map A B) ⊗ₘ (pairUp (I ⊗ I) ≫ r.map B C)) ≫
      eComp SSet (r.obj A) (r.obj B) (r.obj C))).val ≫ pullback.fst C.hom t =
    pullback.fst A.hom t ▷ (I ⊗ I) ≫ (α_ I I I).inv := by
  let h := pairUp I
  let k := pairUp (I ⊗ I)
  have w : ((h ≫ r.map A B) ⊗ₘ (k ≫ r.map B C)) ≫ eComp SSet (r.obj A) (r.obj B) (r.obj C) =
      ((h ⊗ₘ k) ≫ eComp SSet A B C) ≫ r.map A C := by
    erw [← tensorHom_comp_tensorHom_assoc h k (r.map A B) (r.map B C), ← r.map_comp A B C,
      Category.assoc (h ⊗ₘ k)]
    rfl
  erw [w, restrictMappingSpace_fst A C (Over.mk t), SectionEnrichedSlice.family_comp A B C h k]
  simp [h, k, pairUp]
  rfl

-- A right fibration over the discrete base Bool which has a singleton fiber over
-- false and an empty fiber over true. Map it to the identity right fibration.
private abbrev S := (SimplicialObject.const (Type 0)).obj Bool
private abbrev U := (SimplicialObject.const (Type 0)).obj Unit
private abbrev first : U ⟶ S := SSet.const false
private abbrev last : D ⟶ S := SSet.const true
private abbrev R := RightFibrationCategory
private theorem hf : rightFibrations first := by
  have h := (HomotopicalAlgebra.fibration_iff first).mp (SSet.fibration_of_const first)
  rw [kanFibrations_eq_left_inf_right] at h
  exact h.2
private abbrev P : R S := ⟨Over.mk first, hf⟩
private abbrev Q : R S := ⟨Over.mk (𝟙 S), rightFibrations.id_mem _⟩
private abbrev collapse : P ⟶ Q := ⟨Over.homMk first (Category.comp_id _)⟩

private instance : Mono first := ⟨fun _ _ _ ↦ by ext n x; exact @Subsingleton.elim Unit _ _ _⟩

private theorem noPoint (d : D ⟶ pullback first last) : False := by
  have h := congrArg (d ≫ ·) (pullback.condition (f := first) (g := last))
  simp only [first, last, SSet.comp_const] at h
  exact Bool.false_ne_true (congrArg (fun g : D ⟶ S ↦ SSet.yonedaEquiv g) h)

open RightFibrationCategory

-- At the included point the map of pullbacks is an isomorphism. At the omitted point
-- a homotopy inverse to the fiber map would already produce an impossible vertex.
example : pointwiseEquivalences U ((pullbackOrdinary first).map collapse) ∧
    ¬ pointwiseEquivalences S collapse := by
  constructor
  · let f := (Over.pullback first).map collapse.hom
    have h : IsIso f.left := IsIso.of_isIso_fac_right
      (show f.left ≫ pullback.snd (𝟙 S) first = pullback.snd first first from f.w)
    have : IsIso ((Over.forget U).map f) := h
    have : IsIso f := isIso_of_reflects_iso f (Over.forget U)
    intro v
    let g := (Over.pullback v).map f
    change HasSimplicialHomotopyInverse ((Over.forget D).map g)
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)
  · intro h
    obtain ⟨g, _⟩ := h last
    let b : D ⟶ pullback (𝟙 S) last := pullback.lift last (𝟙 D) (by simp)
    exact noPoint (b ≫ g)

end
end LeanFormalizations.Quasicategories.RightFibrationPullbackFunctorTests
