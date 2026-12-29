module

import LeanFormalizations.Quasicategories.SmoothSectionAdjunction
import LeanFormalizations.Quasicategories.Cofinality

open CategoryTheory Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SmoothSectionAdjunctionTests

noncomputable section
open SectionAdjunction

private abbrev I := (Δ[1] : SSet.{0})
private abbrev D := (Δ[0] : SSet.{0})
private abbrev p : I ⟶ D := SSet.stdSimplex.isTerminalObj₀.from I
private abbrev T : Over D := Over.mk (𝟙 D)
private abbrev Z : Over I := Over.mk (fst I (I ⊗ I))

-- On the pullback of the tensored shape the family has payload (x,k), using the
-- independent base and parameter coordinates. Transpose it by the ordinary adjunction.
private def raw : (Over.pullback p).obj (shape T I) ⟶ Z :=
  let x := pullback.snd (shape T I).hom p
  let k := pullback.fst (shape T I).hom p ≫ snd T.left I
  Over.homMk (lift x (lift x k)) (CartesianMonoidalCategory.lift_fst ..)

private def input {R : Over I ⥤ Over D} (adj : Over.pullback p ⊣ R) :
    I ⟶ sectionSpace (R.obj Z).hom T.hom := (family T _ I).symm (adj.homEquiv _ Z raw)

-- Check the actual uncurried map, not just bijectivity on vertices.
example {R : Over I ⥤ Over D} (adj : Over.pullback p ⊣ R) :
    (sectionSpaceHomEquiv _ _ I (input adj ≫ (sectionIso adj Z T).hom)).val =
      lift (fst _ I ≫ pullback.snd T.hom p)
        (lift (fst _ I ≫ pullback.snd T.hom p) (snd _ I)) := by
  have h := congrArg Over.Hom.left (family_transpose adj Z T (input adj))
  erw [comp_sectionIso_hom]
  change ((family _ Z I) _).left = _
  rw [h]
  simp [input, raw, pullbackShape, CartesianMonoidalCategory.comp_lift]

private abbrev zero : D ⟶ I := SSet.stdSimplex.δ (1 : Fin 2)
private abbrev one : D ⟶ I := SSet.stdSimplex.δ (0 : Fin 2)
private abbrev E : Over D := (Over.pullback zero).obj (Over.mk one)

-- The two distinct endpoints have empty intersection. In particular there is no vertex.
private theorem noPoint (a : D ⟶ E.left) : False := by
  have eq := congrArg (a ≫ ·) (pullback.condition (f := one) (g := zero))
  have l : a ≫ pullback.fst one zero = 𝟙 D := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have r : a ≫ pullback.snd one zero = 𝟙 D := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, l, Category.id_comp, ← Category.assoc, r, Category.id_comp] at eq
  exact (by decide : (1 : Fin 2) ≠ 0) (congrArg (fun m : D ⟶ I ↦ SSet.yonedaEquiv m 0) eq)

private theorem hE : rightFibrations E.hom := by
  rintro _ _ _ @⟨n, i, hi⟩
  constructor
  intro a b _
  let v : D ⟶ (Δ[n] : SSet) := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact (noPoint (v ≫ SSet.horn.ι i 0 (Ne.symm (ne_of_gt hi)) ≫ a)).elim

-- Along the initial endpoint of the walking arrow, the dependent product of this empty
-- right fibration has a point over 1, but it cannot lift the edge ending at that point.
example {R : Over D ⥤ Over I} (adj : Over.pullback zero ⊣ R) :
    rightFibrations E.hom ∧ ¬ rightFibrations (R.obj E).hom := by
  refine ⟨hE, fun hr ↦ ?_⟩
  let a := adj.homEquiv (Over.mk one) E (𝟙 E)
  have s : CommSq a.left one (R.obj E).hom (𝟙 I) := ⟨a.w.trans (Category.comp_id _).symm⟩
  obtain ⟨l⟩ := ((rightAnodyneExtensions_terminalEndpoint _ hr).sq_hasLift s).exists_lift
  let b : Over.mk (𝟙 I) ⟶ R.obj E := Over.homMk l.l l.fac_right
  let t := (adj.homEquiv _ E).symm b
  let v : D ⟶ pullback (𝟙 I) zero := pullback.lift zero (𝟙 D) (by simp)
  exact noPoint (v ≫ t.left)

private abbrev j : Over.mk one ⟶ Over.mk (𝟙 I) := Over.homMk one (Category.comp_id _)

-- The terminal endpoint passes every fixed-base test over the walking edge. After
-- pulling it back to zero, precomposition into E has no inverse even on vertices.
example : sectionTestEquivalences I j ∧
    ¬ sectionTestEquivalences D ((Over.pullback zero).map j) := by
  constructor
  · let j' : Over.mk (one ≫ 𝟙 I) ⟶ Over.mk (𝟙 I) := Over.homMk one rfl
    have pass : sectionTestEquivalences I j' := by
      intro W hW
      change HasSimplicialHomotopyInverse (sectionSpaceRestriction one W.hom (𝟙 I) ≫ 𝟙 (sectionSpace W.hom (one ≫ 𝟙 I)))
      rw [Category.comp_id (sectionSpaceRestriction one W.hom (𝟙 I))]
      exact (isRightCofinal_of_rightAnodyne rightAnodyneExtensions_terminalEndpoint) W.hom hW
    simpa only [j', Category.comp_id] using pass
  · intro h
    obtain ⟨g, _⟩ := h E hE
    let ident : D ⟶ sectionSpace E.hom E.hom := (family E E D).symm (Over.homMk (fst E.left D) rfl)
    let A := (Over.pullback zero).obj (Over.mk (𝟙 I))
    let m : shape A D ⟶ E := family A E D (ident ≫ g)
    let v : D ⟶ A.left := pullback.lift zero (𝟙 D) (by simp)
    exact noPoint (lift v (𝟙 D) ≫ m.left)

end
end LeanFormalizations.Quasicategories.SmoothSectionAdjunctionTests
