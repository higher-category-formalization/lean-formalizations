module

import LeanFormalizations.Quasicategories.CovariantLiftFamilyInverse
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# Moving edges and moving endpoints

Test the public comparison on the projection from the walking arrow times
the walking isomorphism. The parameter includes every base edge, including
the identity simplex of Δ[1], and an independent label in the second factor.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  MorphismProperty SSet
open scoped Simplicial

universe u
namespace LeanFormalizations.Quasicategories.CovariantLiftFamilyTests
open SimplicialMappingPath CovariantLiftFamily
noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev E := I.{u} ⊗ coherentIso.{u}
private abbrev p := fst I.{u} coherentIso.{u}
private abbrev K := paths I.{u} ⊗ coherentIso.{u}

private theorem hp : leftFibrations p.{u} := by
  rintro _ _ _ ⟨i, _⟩
  exact coherentIso.rlp_cylinder_fst I _ (show Mono _ by infer_instance)

private def family : K.{u} ⟶ paths E :=
  MonoidalClosed.curry (lift (uncurry (fst (paths I) coherentIso))
    (snd I K ≫ snd (paths I) coherentIso))

private theorem moving : family.{u} ≫ (ihom Δ[1]).map p = fst (paths I) coherentIso := by
  rw [family, ← curry_natural_right, lift_fst, curry_uncurry]

private theorem label : family.{u} ≫ arrowEndpoint E 1 ≫ snd I coherentIso =
    snd (paths I) coherentIso := by
  rw [family, ← Category.assoc, curry_arrowEndpoint, Category.assoc, lift_snd, ← Category.assoc]
  simp [leftCylinderEndpoint]

-- Two different outputs are visible through the parameter map.
private theorem distinct :
    fst (paths I.{u}) coherentIso ≫ arrowEndpoint I 0 ≠
      fst (paths I) coherentIso ≫ arrowEndpoint I 1 := by
  intro h
  let z : Δ[0] ⟶ K.{u} := lift (MonoidalClosed.curry (fst I Δ[0])) (SSet.const coherentIso.x₀)
  have hz := congrArg (z ≫ ·) h
  simp only [z, lift_fst_assoc, curry_arrowEndpoint, leftCylinderEndpoint, lift_fst] at hz
  have he := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ I ↦
    stdSimplex.obj₀Equiv.{u} (f.app _ (stdSimplex.obj₀Equiv.{u}.symm 0))) hz
  change stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 2)) =
    stdSimplex.obj₀Equiv.{u} (stdSimplex.obj₀Equiv.{u}.symm (1 : Fin 2)) at he
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.{u}.symm.injective
    (stdSimplex.obj₀Equiv.{u}.injective he))

-- The same inverse recovers the varying base arrow, initial point and final label.
example : ∃ c : Contraction p.{u}, ∃ g : Vertical c ⟶ paths E,
    g ≫ boundary p = verticalBoundary c ∧
    family ≫ comparison c ≫ g ≫ (ihom Δ[1]).map p = fst (paths I) coherentIso ∧
    family ≫ comparison c ≫ g ≫ arrowEndpoint E 0 = family ≫ arrowEndpoint E 0 ∧
    family ≫ comparison c ≫ g ≫ arrowEndpoint E 1 ≫ snd I coherentIso =
      snd (paths I) coherentIso ∧
    family ≫ comparison c ≫ g ≫ (ihom Δ[1]).map p ≫ arrowEndpoint I 0 ≠
      family ≫ comparison c ≫ g ≫ (ihom Δ[1]).map p ≫ arrowEndpoint I 1 := by
  obtain ⟨c⟩ := exists_contraction p.{u} hp
  obtain ⟨g, hg, _, _⟩ := comparison_inverse c hp
  have h : comparison c ≫ g ≫ boundary p.{u} = boundary p.{u} := by rw [hg, comparison_boundary]
  have h₀ := congrArg (fun k : paths E.{u} ⟶ Boundary p.{u} ↦ k ≫ pullback.snd p.{u} (target p.{u}) ≫ source p.{u}) h
  have h₁ := congrArg (fun k : paths E.{u} ⟶ Boundary p.{u} ↦ k ≫ pullback.fst p.{u} (target p.{u})) h
  have he := congrArg (fun k : paths E.{u} ⟶ Boundary p.{u} ↦ k ≫ pullback.snd p.{u} (target p.{u}) ≫ path p.{u}) h
  simp only [Category.assoc, boundary_input_assoc, input_source, input_path, boundary_end] at h₀ h₁ he
  refine ⟨c, g, hg, by rw [he, moving], by rw [h₀], ?_, ?_⟩
  · rw [← Category.assoc g, ← Category.assoc (comparison c), h₁, label]
  · rw [← Category.assoc g, ← Category.assoc (comparison c), he,
      ← Category.assoc family, moving, ← Category.assoc g, ← Category.assoc (comparison c),
      he, ← Category.assoc family, moving]
    exact distinct

-- Both inverse homotopies preserve the joint boundary in every simplicial degree.
example (c : Contraction p.{u}) :
    ∃ g : Vertical c ⟶ paths E, g ≫ boundary p.{u} = verticalBoundary c ∧
      (∃ H : paths E ⊗ Δ[1] ⟶ paths E, ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = comparison c ≫ g ∧
        H ≫ boundary p.{u} = fst _ Δ[1] ≫ boundary p.{u}) ∧
      (∃ F : Vertical c ⊗ Δ[1] ⟶ Vertical c, ι₀ ≫ F = 𝟙 _ ∧ ι₁ ≫ F = g ≫ comparison c ∧
        F ≫ verticalBoundary c = fst _ Δ[1] ≫ verticalBoundary c) :=
  comparison_inverse c hp

end
end LeanFormalizations.Quasicategories.CovariantLiftFamilyTests
