module

import LeanFormalizations.Quasicategories.SmoothRightFibrationAdjunction
import LeanFormalizations.Quasicategories.SmoothProductProjections
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.SmoothRightFibrationAdjunctionTests

open RightFibrationCategory SimplicialComponents

noncomputable section

private abbrev S := ⊤_ SSet.{0}
private abbrev X := (SimplicialObject.const (Type 0)).obj Bool
private abbrev Z := (SimplicialObject.const (Type 0)).obj (Bool × Bool)
private abbrev p := terminal.from X
private abbrev q : Z ⟶ X := (SimplicialObject.const (Type 0)).map (TypeCat.ofHom Prod.fst)

private theorem hq : rightFibrations q := by
  have h := (HomotopicalAlgebra.fibration_iff q).mp (SSet.fibration_of_const q)
  rw [kanFibrations_eq_left_inf_right] at h
  exact h.2

private abbrev A : RightFibrationCategory S := ⟨Over.mk (𝟙 S), rightFibrations.id_mem _⟩
private abbrev B : RightFibrationCategory X := ⟨Over.mk q, hq⟩
private abbrev T := (pullbackOrdinary p).obj A
private abbrev s (k : Bool → Bool) : T ⟶ B :=
  let i : X ⟶ Z := (SimplicialObject.const (Type 0)).map
    (TypeCat.ofHom (fun b ↦ (b, k b)))
  ⟨Over.homMk (T.obj.hom ≫ i) (by erw [Category.assoc, show i ≫ q = 𝟙 X from rfl, Category.comp_id])⟩
private abbrev toggle : B ⟶ B :=
  ⟨Over.homMk ((SimplicialObject.const (Type 0)).map
    (TypeCat.ofHom (fun z : Bool × Bool ↦ (z.1, z.1 ^^ z.2)))) rfl⟩

-- Both sections agree on false. Toggling only the true fiber distinguishes them.
private theorem toggled : s (fun _ ↦ false) ≫ toggle = s id := by
  apply InducedCategory.hom_ext
  apply Over.OverMorphism.ext
  ext n x
  change (T.obj.hom.app n x, T.obj.hom.app n x ^^ false) = (T.obj.hom.app n x, T.obj.hom.app n x)
  rw [Bool.xor_false]

private theorem distinct :
    (projection _).map (s (fun _ ↦ false)) ≠ (projection _).map (s id) := by
  intro eq
  obtain ⟨H, _⟩ := (projection_map_eq_iff _ _).1 eq
  let a : X ⟶ T.obj.left := pullback.lift p (𝟙 X) (by simp)
  have ha : a ≫ T.obj.hom = 𝟙 X := pullback.lift_snd ..
  let path : Δ[1] ⟶ Z := lift (SSet.const (true : X _⦋0⦌) ≫ a) (𝟙 _) ≫ H.h
  have h₀ := congrArg (fun f : T.obj.left ⟶ Z ↦ f.app (op ⦋0⦌) (a.app _ true)) H.h₀
  have h₁ := congrArg (fun f : T.obj.left ⟶ Z ↦ f.app (op ⦋0⦌) (a.app _ true)) H.h₁
  have ea : T.obj.hom.app (op ⦋0⦌) (a.app _ true) = true :=
    congrArg (fun f : X ⟶ X ↦ f.app (op ⦋0⦌) true) ha
  have h : (true, false) = (true, true) := by
    have e₀ : Z.δ 1 (yonedaEquiv path) = (true, false) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp,
        stdSimplex.δ_one_eq_const, yonedaEquiv_const]
      refine h₀.trans ?_
      change (T.obj.hom.app (op ⦋0⦌) (a.app _ true), false) = _
      rw [ea]
    have e₁ : Z.δ 0 (yonedaEquiv path) = (true, true) := by
      rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp,
        stdSimplex.δ_zero_eq_const, yonedaEquiv_const]
      refine h₁.trans ?_
      change (T.obj.hom.app (op ⦋0⦌) (a.app _ true), T.obj.hom.app (op ⦋0⦌) (a.app _ true)) = _
      rw [ea]
    exact e₀.symm.trans e₁
  contradiction

private abbrev hp := smoothMaps_terminal_from X

variable {R : Over X ⥤ Over S} (adj : Over.pullback p ⊣ R)

private abbrev transpose (k : Bool → Bool) : A ⟶ (depProdOrdinary hp adj).obj B :=
  ⟨adj.homEquiv A.obj B.obj (s k).hom⟩

-- The actual slice transposes stay distinct after localization.
example : (projection _).map (transpose adj (fun _ ↦ false)) ≠
    (projection _).map (transpose adj id) := by
  intro h
  apply distinct
  apply ((pullbackComponentsAdjunction hp adj).homEquiv
    ((projection _).obj A) ((projection _).obj B)).injective
  exact (pullbackComponentsAdjunction_homEquiv hp adj A B _).trans
    (h.trans (pullbackComponentsAdjunction_homEquiv hp adj A B _).symm)

-- The descended right adjoint acts by the true-fiber toggle on these two transposes.
example : (projection _).map (transpose adj (fun _ ↦ false)) ≫
    (depProdComponents hp adj).map ((projection (RightFibrationCategory X)).map toggle) =
    (projection _).map (transpose adj id) := by
  let P := projection (RightFibrationCategory S)
  let t := transpose adj (fun _ ↦ false)
  refine (congrArg (fun k ↦ P.map t ≫ k) (depProdComponents_map_projection hp adj toggle)).trans ?_
  refine (P.map_comp t ((depProdOrdinary hp adj).map toggle)).symm.trans ?_
  apply congrArg P.map
  apply InducedCategory.hom_ext
  change adj.homEquiv A.obj B.obj (s (fun _ ↦ false)).hom ≫ R.map toggle.hom =
    adj.homEquiv A.obj B.obj (s id).hom
  refine (adj.homEquiv_naturality_right (X := A.obj) (s (fun _ ↦ false)).hom toggle.hom).symm.trans ?_
  exact congrArg (adj.homEquiv A.obj B.obj) (congrArg (fun f : T ⟶ B ↦ f.hom) toggled)

example : (componentFunctor (pullbackFunctor p)).IsLeftAdjoint :=
  pullbackComponents_isLeftAdjoint hp

end

end LeanFormalizations.Quasicategories.SmoothRightFibrationAdjunctionTests
