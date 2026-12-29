module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Freely adjoining inverse triangles

Cisinski, *Higher Categories and Homotopical Algebra*, §3.3.1 and Proposition
3.3.2. An outer triangle horn contains the original edge and the degenerate
diagonal. Attaching its missing face and the triangle in one pushout
realizes the free attachment of the corresponding inverse.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.CisinskiFreeInverse

private theorem endpoint_collapse (i : Fin 2) :
    stdSimplex.δ i ≫ stdSimplex.σ.{u} (0 : Fin 1) = 𝟙 (Δ[0] : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

private noncomputable def leftHorn {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (Λ[2, (0 : Fin 3)] : SSet.{u}) ⟶ X :=
  horn₂₀.isPushout.desc f (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ f) (by
    rw [← Category.assoc (stdSimplex.δ _) (stdSimplex.σ (0 : Fin 1)), endpoint_collapse, Category.id_comp])

private noncomputable def rightHorn {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (Λ[2, (2 : Fin 3)] : SSet.{u}) ⟶ X :=
  horn₂₂.isPushout.desc (stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ f) f (by
    rw [← Category.assoc (stdSimplex.δ _) (stdSimplex.σ (0 : Fin 1)), endpoint_collapse, Category.id_comp])

variable {X Y : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X)

private noncomputable abbrev LeftAttachment :=
  pushout (leftHorn f) (horn 2 (0 : Fin 3)).ι

private noncomputable abbrev leftInclusion : X ⟶ LeftAttachment f := pushout.inl _ _
private noncomputable abbrev leftCell : (Δ[2] : SSet.{u}) ⟶ LeftAttachment f := pushout.inr _ _

/-- The free extension of `X` by a left and a right inverse of `f`. -/
noncomputable def attachment : SSet.{u} :=
  pushout (rightHorn (f ≫ leftInclusion f)) (horn 2 (2 : Fin 3)).ι

private noncomputable abbrev rightInclusion : LeftAttachment f ⟶ attachment f :=
  pushout.inl _ _

/-- The original simplicial set inside the free inverse attachment. -/
noncomputable def inclusion : X ⟶ attachment f :=
  leftInclusion f ≫ rightInclusion f

/-- The triangle whose first edge is the original arrow. Its last edge
is the supplied left inverse. -/
noncomputable def leftTriangle : (Δ[2] : SSet.{u}) ⟶ attachment f :=
  leftCell f ≫ rightInclusion f

/-- The triangle whose last edge is the original arrow. Its first edge
is the supplied right inverse. -/
noncomputable def rightTriangle : (Δ[2] : SSet.{u}) ⟶ attachment f :=
  pushout.inr _ _

private theorem left_boundary (g : X ⟶ Y) (t : (Δ[2] : SSet.{u}) ⟶ Y)
    (h : leftHorn f ≫ g = (horn 2 (0 : Fin 3)).ι ≫ t) :
    stdSimplex.δ (2 : Fin 3) ≫ t = f ≫ g ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ f ≫ g := by
  have h₀ := congrArg (horn₂₀.ι₀₁ ≫ ·) h
  have h₁ := congrArg (horn₂₀.ι₀₂ ≫ ·) h
  rw [← Category.assoc, ← Category.assoc, horn.ι_ι] at h₀ h₁
  rw [leftHorn, horn₂₀.isPushout.inl_desc] at h₀
  rw [leftHorn, horn₂₀.isPushout.inr_desc, Category.assoc, Category.assoc] at h₁
  exact ⟨h₀.symm, h₁.symm⟩

/-- Faces of the freely attached left inverse triangle. -/
theorem leftTriangle_faces :
    stdSimplex.δ (2 : Fin 3) ≫ leftTriangle f = f ≫ inclusion f ∧
      stdSimplex.δ (1 : Fin 3) ≫ leftTriangle f =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ f ≫ inclusion f := by
  have h := left_boundary f (inclusion f) (leftTriangle f) (by
    simp only [inclusion, leftTriangle, ← Category.assoc]
    rw [pushout.condition])
  exact h

/-- Faces of the freely attached right inverse triangle. -/
theorem rightTriangle_faces :
    stdSimplex.δ (0 : Fin 3) ≫ rightTriangle f = f ≫ inclusion f ∧
      stdSimplex.δ (1 : Fin 3) ≫ rightTriangle f =
        stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ f ≫ inclusion f := by
  have h := pushout.condition (f := rightHorn (f ≫ leftInclusion f))
    (g := (horn 2 (2 : Fin 3)).ι)
  have h₀ := congrArg (horn₂₂.ι₁₂ ≫ ·) h
  have h₁ := congrArg (horn₂₂.ι₀₂ ≫ ·) h
  rw [← Category.assoc, ← Category.assoc, horn.ι_ι] at h₀ h₁
  rw [rightHorn, horn₂₂.isPushout.inr_desc] at h₀
  rw [rightHorn, horn₂₂.isPushout.inl_desc] at h₁
  simp only [Category.assoc] at h₀ h₁
  rw [rightTriangle, inclusion]
  exact ⟨h₀.symm, h₁.symm⟩

/-- The original map and the two named inverse triangles determine a
unique extension to the free inverse attachment. -/
theorem existsUnique_extension (g : X ⟶ Y) (l r : (Δ[2] : SSet.{u}) ⟶ Y)
    (hl₀ : stdSimplex.δ (2 : Fin 3) ≫ l = f ≫ g)
    (hl₁ : stdSimplex.δ (1 : Fin 3) ≫ l = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ f ≫ g)
    (hr₀ : stdSimplex.δ (0 : Fin 3) ≫ r = f ≫ g)
    (hr₁ : stdSimplex.δ (1 : Fin 3) ≫ r = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ f ≫ g) :
    ∃! k : attachment f ⟶ Y,
      inclusion f ≫ k = g ∧ leftTriangle f ≫ k = l ∧ rightTriangle f ≫ k = r := by
  have hL : leftHorn f ≫ g = (horn 2 (0 : Fin 3)).ι ≫ l := by
    apply horn₂₀.isPushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc, horn.ι_ι, hl₀, leftHorn,
        horn₂₀.isPushout.inl_desc]
    · rw [← Category.assoc, ← Category.assoc, horn.ι_ι, hl₁, leftHorn,
        horn₂₀.isPushout.inr_desc, Category.assoc, Category.assoc]
  let gL : LeftAttachment f ⟶ Y := pushout.desc g l hL
  have gLeft : leftInclusion f ≫ gL = g := pushout.inl_desc _ _ _
  have hR : rightHorn (f ≫ leftInclusion f) ≫ gL = (horn 2 (2 : Fin 3)).ι ≫ r := by
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, ← Category.assoc, horn.ι_ι, hr₁, rightHorn,
        horn₂₂.isPushout.inl_desc]
      simp only [Category.assoc, gLeft]
    · rw [← Category.assoc, ← Category.assoc, horn.ι_ι, hr₀, rightHorn,
        horn₂₂.isPushout.inr_desc, Category.assoc, gLeft]
  let k : attachment f ⟶ Y := pushout.desc gL r hR
  have kLeft : rightInclusion f ≫ k = gL := pushout.inl_desc _ _ _
  have hK : inclusion f ≫ k = g ∧ leftTriangle f ≫ k = l ∧ rightTriangle f ≫ k = r := by
    refine ⟨?_, ?_, pushout.inr_desc _ _ _⟩
    · rw [inclusion, Category.assoc, kLeft, gLeft]
    · rw [leftTriangle, Category.assoc, kLeft]
      exact pushout.inr_desc _ _ _
  refine ⟨k, hK, fun k' hk' => ?_⟩
  apply pushout.hom_ext
  · apply pushout.hom_ext
    · have hs := hk'.1.trans hK.1.symm
      simp only [inclusion, Category.assoc] at hs
      exact hs
    · have hs := hk'.2.1.trans hK.2.1.symm
      simp only [leftTriangle, Category.assoc] at hs
      exact hs
  · exact hk'.2.2.trans hK.2.2.symm

/-- The inclusion into the free inverse attachment is Kan–Quillen anodyne. -/
theorem anodyneExtensions_inclusion : anodyneExtensions (inclusion f) := by
  rw [inclusion]
  refine anodyneExtensions.comp_mem _ _ ?_ ?_
  · exact anodyneExtensions.of_isPushout
      (IsPushout.of_hasPushout (leftHorn f) (horn 2 0).ι)
      (anodyneExtensions.horn_ι (0 : Fin 3))
  · exact anodyneExtensions.of_isPushout
      (IsPushout.of_hasPushout (rightHorn (f ≫ leftInclusion f)) (horn 2 2).ι)
      (anodyneExtensions.horn_ι (2 : Fin 3))

/-- The object in Cisinski's Definition 3.3.3 is the free inverse attachment
of the standard edge to itself. -/
@[expose] noncomputable def interval : SSet.{u} :=
  attachment (𝟙 (Δ[1] : SSet.{u}))

/-- The original forward edge of Cisinski's interval. -/
@[expose] noncomputable def intervalEdge : (Δ[1] : SSet.{u}) ⟶ interval.{u} :=
  inclusion (𝟙 (Δ[1] : SSet.{u}))

end LeanFormalizations.Quasicategories.CisinskiFreeInverse
