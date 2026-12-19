module

import LeanFormalizations.Quasicategories.RightFibrationRelativeLift
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.CodiscreteNerveProjection

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationRelativeLiftTests

open SSet

universe u

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev D := (Δ[0] : SSet.{0})
private abbrev K := nerve (Codiscrete Bool)
private abbrev E := I ⊗ K
private abbrev p : E ⟶ I := fst I K
private abbrev label (b : Bool) {T : SSet.{0}} : T ⟶ K :=
  SSet.const (nerveEquiv.symm (Codiscrete.mk b))

-- The deformation is vertical over the whole walking edge. At time zero it retains the
-- original label; at time one it has the selected label, regardless of the input sheet.
private def move : E ⊗ I ⟶ K := (codiscreteNerveHomEquivVertices _ _).symm
  (fun z ↦ if z.2 0 = 0 then z.1.2.obj 0 else Codiscrete.mk true)

private def H : E ⊗ I ⟶ E := lift (fst E I ≫ p) move
private abbrev sec : I ⟶ E := lift (𝟙 I) (label true)

private theorem h₀ : SSet.ι₀ ≫ H = 𝟙 E := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [H, p]
  · rw [Category.assoc, H, lift_snd, Category.id_comp]
    apply (codiscreteNerveHomEquivVertices E Bool).injective
    funext x
    rw [codiscreteNerveHomEquivVertices_comp_apply, move, Equiv.apply_symm_apply]
    rfl

private theorem h₁ : SSet.ι₁ ≫ H = p ≫ sec := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [H, sec, p]
  · simp only [Category.assoc, H, sec, lift_snd]
    apply (codiscreteNerveHomEquivVertices E Bool).injective
    funext x
    rw [codiscreteNerveHomEquivVertices_comp_apply, move, Equiv.apply_symm_apply]
    rfl

private theorem hp : rightFibrations p := by
  have hl := trivialKanFibration_fst_nerveCodiscrete I Bool
  rw [← SSet.rlp_monomorphisms] at hl
  rintro _ _ _ @⟨n, j, hj⟩
  exact hl _ (by infer_instance)

private abbrev x : Over I := Over.mk p
private abbrev y : Over I := Over.mk (𝟙 I)
private abbrev f : x ⟶ y := Over.homMk p (Category.comp_id _)
private abbrev g : y ⟶ x := Over.homMk sec (lift_fst _ _)
private abbrev v : D ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev aShape : Over I := Over.mk v
private abbrev i : aShape ⟶ y := Over.homMk v (Category.comp_id _)
private abbrev a : aShape ⟶ x := Over.homMk (lift v (label false)) (lift_fst _ _)

-- The obvious lift in the dominating object works, but its composite with the chosen
-- section takes the wrong label at the boundary.
private theorem wrongBoundary : i ≫ g ≠ a := by
  intro h
  have hlabel := congrArg (fun k : aShape ⟶ x ↦ k.left ≫ snd I K) h
  change (v ≫ sec) ≫ snd I K = lift v (label false) ≫ snd I K at hlabel
  rw [Category.assoc, show sec ≫ snd I K = label true from lift_snd _ _, lift_snd] at hlabel
  have h' := congrArg (fun k : D ⟶ K ↦ ((k.app _ (stdSimplex.obj₀Equiv.symm 0)).obj 0).as) hlabel
  exact Bool.noConfusion h'

-- Rectification changes that approximate lift and retains the *whole* prescribed
-- boundary cylinder, not just its endpoints. Projection is fixed over Δ¹.
example : ∃ (l : y ⟶ x) (L : I ⊗ I ⟶ E), i ≫ l = a ∧ l ≠ g ∧
    SSet.ι₀ ≫ L = l.left ∧ SSet.ι₁ ≫ L = sec ∧ v ▷ I ≫ L = a.left ▷ I ≫ H ∧ L ≫ p = fst I I := by
  have comp : i ≫ 𝟙 y = a ≫ f := by
    apply Over.OverMorphism.ext
    change v ≫ 𝟙 I = lift v (label false) ≫ fst I K
    simp
  have base : H ≫ p = fst E I ≫ p := lift_fst _ _
  obtain ⟨l, L, hl, hstart, hend, hside, hbase⟩ :=
    exists_rectifiedExtension_over i hp f g H h₀ h₁ base a (𝟙 y) comp
  refine ⟨l, L, hl, fun e ↦ wrongBoundary (e ▸ hl), hstart, ?_, hside, ?_⟩
  · change SSet.ι₁ ≫ L = 𝟙 I ≫ sec at hend
    simpa only [Category.id_comp] using hend
  · change L ≫ p = fst I I ≫ 𝟙 I at hbase
    simpa only [Category.comp_id] using hbase

-- Now move the base point in time: the base cylinder is the *second* projection.
-- Every lift produced by the relative extension must change its projection from 0 to 1.
example : ∃ L : I ⊗ I ⟶ E,
    v ▷ I ≫ L = lift (snd D I) (label false) ∧
    SSet.ι₁ ≫ L = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (label false) ∧
    L ≫ p = snd I I ∧ (SSet.ι₀ ≫ L) ≫ p ≠ (SSet.ι₁ ≫ L) ≫ p := by
  let side : D ⊗ I ⟶ E := lift (snd D I) (label false)
  let top : I ⟶ E := lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (label false)
  obtain ⟨L, hs, ht, hb⟩ := exists_relativeCylinderLift_of_rightFibrations v p hp side top (snd I I)
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp [side, top, SSet.comp_const]
      · simp only [Category.assoc, side, top, lift_snd]
        rfl)
    (by simp [side, p]) (by simp [top, p])
  refine ⟨L, hs, ht, hb, ?_⟩
  intro eq
  rw [Category.assoc, Category.assoc, hb, SSet.ι₀_snd, SSet.ι₁_snd] at eq
  have h := congrArg (fun k : I ⟶ I ↦ (k.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) 0) eq
  exact (by decide : (0 : Fin 2) ≠ 1) h

-- Interchanging the endpoints over a freely varying base would require a lift
-- of the initial coface through every right fibration. That implication is false.
example : ∃ (X S : SSet.{0}) (p : X ⟶ S), rightFibrations p ∧
    HasLiftingProperty (stdSimplex.δ (0 : Fin 2)) p ∧
      ¬ HasLiftingProperty (stdSimplex.δ (1 : Fin 2)) p := by
  by_contra! h
  apply not_isRightCofinal_initialEndpoint.{0}
  apply isRightCofinal_of_rightAnodyne
  intro X S p hp
  exact h X S p hp (rightAnodyneExtensions_terminalEndpoint p hp)

-- Source-side check: the terminal prism also occurs in Cisinski Lemma 4.4.10
-- (printed p. 158). The existing deformation criterion applies to the printed
-- interval-first homotopy after swapping factors. It does not even require r to be a retraction.
example {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (r : B ⟶ A) (_retract : i ≫ r = 𝟙 A)
    (h : (Δ[1] : SSet.{u}) ⊗ B ⟶ B)
    (at₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ h = 𝟙 B)
    (at₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ h = r ≫ i)
    (fixed : Δ[1] ◁ i ≫ h = snd _ _ ≫ i) : rightAnodyneExtensions i := by
  refine rightAnodyneExtensions_of_deformation i r ((β_ B Δ[1]).hom ≫ h) (fst A Δ[1]) ?_ ?_ ?_
  · simpa [SSet.ι₀] using at₀
  · simpa [SSet.ι₁] using at₁
  · rw [BraidedCategory.braiding_naturality_left_assoc, fixed, braiding_hom_snd_assoc]

#print axioms exists_relativeCylinderLift_of_rightFibrations
#print axioms exists_rectifiedExtension_over
#print axioms surjective_restriction_of_homotopyDomination

end

end LeanFormalizations.Quasicategories.RightFibrationRelativeLiftTests
