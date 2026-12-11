module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns

/-!
# Base change of relative simplicial deformations along Kan fibrations

Lift the entire deformation of the base while fixing the given pullback
subcomplex and the last endpoint. Its first endpoint factors through the
pullback, giving the strict retraction there. This is a Kan lifting input to the
gluing step in Lurie, HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem anodyneExtensions_terminalVertexStdSimplexOne :
    anodyneExtensions (stdSimplex.δ.{u} (0 : Fin 2)) := by
  have hhorn : horn.{u} 1 (1 : Fin 2) = stdSimplex.face {(0 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn (0 : Fin 2) (1 : Fin 2) (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    intro k
    obtain ⟨k, hk⟩ := k
    fin_cases k
    · exact le_rfl
    · exact (hk rfl).elim
  let e : (stdSimplex.face.{u} {(0 : Fin 2)}ᶜ : SSet.{u}) ≅ (horn 1 (1 : Fin 2) : SSet.{u}) :=
    ⟨Subcomplex.homOfLE hhorn.ge, Subcomplex.homOfLE hhorn.le, rfl, rfl⟩
  apply (anodyneExtensions.arrow_mk_iso_iff
    (Arrow.isoMk ((stdSimplex.faceSingletonComplIso 0) ≪≫ e) (Iso.refl _) ?_)).2
  · exact anodyneExtensions.horn_ι 1
  · change ((stdSimplex.faceSingletonComplIso 0).hom ≫
      Subcomplex.homOfLE hhorn.ge) ≫ (horn 1 (1 : Fin 2)).ι =
        stdSimplex.δ (0 : Fin 2) ≫ 𝟙 _
    rw [Category.assoc, Subcomplex.homOfLE_ι, stdSimplex.faceSingletonComplIso_hom_ι,
      Category.comp_id]

private theorem whiskerLeft_terminalVertex (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X (Δ[0] : SSet.{u}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- A relative simplicial deformation retraction pulls back along a Kan
fibration. The resulting homotopy projects to the original deformation on
the base and is constant on the actual pullback inclusion. -/
theorem exists_pullback_relativeDeformationRetraction {A B E : SSet.{u}}
    (i : A ⟶ B) [Mono i] (p : E ⟶ B) [Fibration p] (r : B ⟶ A) (hr : i ≫ r = 𝟙 A)
    (H : B ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ H = r ≫ i) (h₁ : SSet.ι₁ ≫ H = 𝟙 B)
    (hi : (i ▷ (Δ[1] : SSet.{u})) ≫ H = fst A Δ[1] ≫ i) :
    ∃ (s : E ⟶ pullback i p) (K : E ⊗ Δ[1] ⟶ E),
      pullback.snd i p ≫ s = 𝟙 _ ∧
      s ≫ pullback.fst i p = p ≫ r ∧
      SSet.ι₀ ≫ K = s ≫ pullback.snd i p ∧ SSet.ι₁ ≫ K = 𝟙 E ∧
      (pullback.snd i p ▷ (Δ[1] : SSet.{u})) ≫ K = fst (pullback i p) Δ[1] ≫ pullback.snd i p ∧
      K ≫ p = (p ▷ (Δ[1] : SSet.{u})) ≫ H := by
  let T := pullback i p
  let j : T ⟶ E := pullback.snd i p
  let a : T ⟶ A := pullback.fst i p
  let d := stdSimplex.δ.{u} (0 : Fin 2)
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j d
  let last := fst E (Δ[0] : SSet.{u})
  let side := fst T (Δ[1] : SSet.{u}) ≫ j
  have compat : (j ▷ (Δ[0] : SSet.{u})) ≫ last = (T ◁ d) ≫ side := by
    dsimp only [last, d, side]
    rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst,
      CartesianMonoidalCategory.whiskerRight_fst]
  let boundary := pp.isPushout.desc last side compat
  let over := (p ▷ (Δ[1] : SSet.{u})) ≫ H
  have base : a ≫ i = j ≫ p := pullback.condition
  let sq : CommSq boundary pp.ι p over := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change fst E Δ[0] ≫ p = E ◁ stdSimplex.δ (0 : Fin 2) ≫ (p ▷ Δ[1]) ≫ H
      rw [whiskerLeft_terminalVertex, Category.assoc, SSet.ι₁_comp_assoc, h₁,
        Category.comp_id]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (fst T Δ[1] ≫ j) ≫ p = (j ▷ Δ[1]) ≫ (p ▷ Δ[1]) ≫ H
      rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight_assoc, ← base,
        MonoidalCategory.comp_whiskerRight_assoc, hi,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]⟩
  have hp := (HomotopicalAlgebra.fibration_iff _).1 (inferInstance : Fibration p)
  have lifting := anodyneExtensions_pushoutObjObjι pp anodyneExtensions_terminalVertexStdSimplexOne p hp
  obtain ⟨filling⟩ := (lifting.sq_hasLift sq).exists_lift
  let K := filling.l
  have hproj : K ≫ p = over := filling.fac_right
  have hside : (j ▷ (Δ[1] : SSet.{u})) ≫ K = side := by
    have leg : pp.inr ≫ pp.ι = j ▷ (Δ[1] : SSet.{u}) := pp.inr_ι
    rw [← leg, Category.assoc]
    change pp.inr ≫ pp.ι ≫ filling.l = side
    rw [filling.fac_left, pp.isPushout.inr_desc]
  have hlast : (E ◁ d) ≫ K = last := by
    have leg : pp.inl ≫ pp.ι = E ◁ d := pp.inl_ι
    rw [← leg, Category.assoc]
    change pp.inl ≫ pp.ι ≫ filling.l = last
    rw [filling.fac_left, pp.isPushout.inl_desc]
  have hK₁ : SSet.ι₁ ≫ K = 𝟙 E := by
    rw [show E ◁ d = last ≫ SSet.ι₁ from whiskerLeft_terminalVertex E, Category.assoc] at hlast
    let e := CartesianMonoidalCategory.lift (𝟙 E) (stdSimplex.isTerminalObj₀.from E)
    have he : e ≫ last = 𝟙 E := CartesianMonoidalCategory.lift_fst _ _
    simpa only [← Category.assoc, he, Category.id_comp] using congrArg (e ≫ ·) hlast
  have start : (p ≫ r) ≫ i = (SSet.ι₀ ≫ K) ≫ p := by
    rw [Category.assoc, Category.assoc, hproj]
    change p ≫ r ≫ i = SSet.ι₀ ≫ (p ▷ Δ[1]) ≫ H
    rw [SSet.ι₀_comp_assoc, h₀]
  let s : E ⟶ T := pullback.lift (p ≫ r) (SSet.ι₀ ≫ K) start
  refine ⟨s, K, ?_, pullback.lift_fst _ _ _, (pullback.lift_snd _ _ _).symm, hK₁, hside, hproj⟩
  apply pullback.hom_ext
  · change (j ≫ s) ≫ a = 𝟙 T ≫ a
    rw [Category.assoc, show s ≫ a = p ≫ r from pullback.lift_fst _ _ _, ← Category.assoc,
      ← base, Category.assoc, hr, Category.comp_id, Category.id_comp]
  · change (j ≫ s) ≫ j = 𝟙 T ≫ j
    rw [Category.assoc, show s ≫ j = SSet.ι₀ ≫ K from pullback.lift_snd _ _ _,
      ← SSet.ι₀_comp_assoc, hside]
    simp [side]

/-- The actual pullback leg of a monomorphism with such a deformation is an
ordinary anodyne extension. -/
theorem anodyneExtensions_pullback_snd_of_relativeDeformation {A B E : SSet.{u}}
    (i : A ⟶ B) [Mono i] (p : E ⟶ B) [Fibration p] (r : B ⟶ A) (hr : i ≫ r = 𝟙 A)
    (H : B ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ H = r ≫ i) (h₁ : SSet.ι₁ ≫ H = 𝟙 B)
    (hi : (i ▷ (Δ[1] : SSet.{u})) ≫ H = fst A Δ[1] ≫ i) :
    anodyneExtensions (pullback.snd i p) := by
  obtain ⟨s, K, hs, _, hK₀, hK₁, hKside, _⟩ :=
    exists_pullback_relativeDeformationRetraction i p r hr H h₀ h₁ hi
  apply LeanFormalizations.CompleteSegalSpaces.anodyneExtensions_of_compatible_deformation
    s K (fst (pullback i p) (Δ[1] : SSet.{u})) hK₀ hK₁ _ _ hKside
  · simp [hs]
  · simp

end LeanFormalizations.Quasicategories
