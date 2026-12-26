module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Topology.Category.TopPair

import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-!
# Homotopy invariance for relative singular homology

Singularization sends a topological pair to the pair of its singular simplicial sets.
Projection from the cylinder of a pair induces an isomorphism on relative homology.
The two endpoints therefore induce equal maps, yielding homotopy invariance.
-/

@[expose] public section

open AlgebraicTopology CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory
open HomologicalComplex
open scoped unitInterval

universe w v u

namespace TopPair

/-- The subspace, ambient space, and inclusion of a pair after singularization. -/
noncomputable def toSSetPair : TopPair.{w} ⥤ SSetPair.{w} where
  obj P := by
    have : Mono P.map := (TopCat.mono_iff_injective _).2 P.isEmbedding_map.injective
    exact SSetPair.of (TopCat.toSSet.map P.map)
  map {P Q} f := SSetPair.homMk (TopCat.toSSet.map (Hom.snd f))
    (TopCat.toSSet.map (Hom.fst f)) (by
      change TopCat.toSSet.map (Hom.snd f) ≫ TopCat.toSSet.map Q.map =
        TopCat.toSSet.map P.map ≫ TopCat.toSSet.map (Hom.fst f)
      rw [← Functor.map_comp, ← Functor.map_comp, Hom.w])
  map_id P := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact TopCat.toSSet.map_id P.snd
    · exact TopCat.toSSet.map_id P.fst
  map_comp f g := by
    apply MorphismProperty.Arrow.Hom.ext
    · exact TopCat.toSSet.map_comp (Hom.snd f) (Hom.snd g)
    · exact TopCat.toSSet.map_comp (Hom.fst f) (Hom.fst g)

noncomputable section

private def cylinder (P : TopPair.{w}) : TopPair.{w} :=
  TopPair.of (P.map ▷ TopCat.I) (P.isEmbedding_map.prodMap Topology.IsEmbedding.id)

private abbrev spaceProjection (X : TopCat.{w}) : X ⊗ TopCat.I ⟶ X :=
  SemiCartesianMonoidalCategory.fst X TopCat.I

private def projection (P : TopPair.{w}) : cylinder P ⟶ P :=
  TopPair.ofHom (spaceProjection P.fst) (spaceProjection P.snd)

private def endpoint₀ (P : TopPair.{w}) : P ⟶ cylinder P :=
  TopPair.ofHom TopCat.ι₀ TopCat.ι₀ (TopCat.ι₀_comp P.map)

private def endpoint₁ (P : TopPair.{w}) : P ⟶ cylinder P :=
  TopPair.ofHom TopCat.ι₁ TopCat.ι₁ (TopCat.ι₁_comp P.map)

private theorem endpoint₀_projection (P : TopPair.{w}) : endpoint₀ P ≫ projection P = 𝟙 P :=
  MorphismProperty.Arrow.Hom.ext (TopCat.ι₀_fst _) (TopCat.ι₀_fst _)

private theorem endpoint₁_projection (P : TopPair.{w}) : endpoint₁ P ≫ projection P = 𝟙 P :=
  MorphismProperty.Arrow.Hom.ext (TopCat.ι₁_fst _) (TopCat.ι₁_fst _)

private def projectionHomotopy (X : TopCat.{w}) :
    TopCat.Homotopy (spaceProjection X ≫ TopCat.ι₀) (𝟙 (X ⊗ TopCat.I)) where
  toFun z := (z.2.1, TopCat.I.homeomorph.symm (z.1 * TopCat.I.homeomorph z.2.2))
  continuous_toFun := by
    refine continuous_snd.fst.prodMk (TopCat.I.homeomorph.symm.continuous.comp ?_)
    exact ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (TopCat.I.homeomorph.continuous.comp continuous_snd.snd))).subtype_mk _
  map_zero_left z := by
    change (z.1, TopCat.I.homeomorph.symm (0 * TopCat.I.homeomorph z.2)) = (z.1, (0 : TopCat.I))
    rw [zero_mul]
    rfl
  map_one_left z := by
    change (z.1, TopCat.I.homeomorph.symm (1 * TopCat.I.homeomorph z.2)) = (z.1, z.2)
    rw [one_mul, Homeomorph.symm_apply_apply]

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C]

private theorem quasiIso_singular_projection (X : TopCat.{w}) (R : C) :
    QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map (spaceProjection X)) R) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let F := (singularHomologyFunctor C n).obj R
  change IsIso (F.map (spaceProjection X))
  refine ⟨F.map TopCat.ι₀, ?_, ?_⟩
  · have h := (projectionHomotopy X).congr_homologyMap_singularChainComplexFunctor R n
    change F.map (spaceProjection X ≫ TopCat.ι₀) = F.map (𝟙 _) at h
    rw [← F.map_comp, h, F.map_id]
  · rw [← F.map_comp, TopCat.ι₀_fst, F.map_id]

private def mapChainShortComplex {P Q : SSetPair.{w}} (f : P ⟶ Q) (R : C) :
    P.chainComplexShortComplex R ⟶ Q.chainComplexShortComplex R where
  τ₁ := SSet.chainComplexMap f.left R
  τ₂ := SSet.chainComplexMap f.right R
  τ₃ := SSetPair.chainComplexMap f R
  comm₁₂ := by
    let F := (SSet.chainComplexFunctor C).obj R
    change F.map f.left ≫ F.map Q.hom = F.map P.hom ≫ F.map f.right
    rw [← F.map_comp, ← F.map_comp, MorphismProperty.Arrow.w]
  comm₂₃ := ((SSetPair.chainComplexFunctorπ C).app R).naturality f

private theorem quasiIso_pairProjection (P : TopPair.{w}) (R : C) :
    QuasiIso (SSetPair.chainComplexMap (toSSetPair.map (projection P)) R) :=
  HomologySequence.quasiIso_τ₃ (mapChainShortComplex (toSSetPair.map (projection P)) R)
    ((toSSetPair.obj (cylinder P)).shortExact_chainComplexShortComplex R)
    ((toSSetPair.obj P).shortExact_chainComplexShortComplex R)
    (quasiIso_singular_projection P.snd R) (quasiIso_singular_projection P.fst R)

/-- Homotopic maps of topological pairs induce equal maps on relative singular homology. -/
theorem Homotopy.congr_singularHomologyMap {P Q : TopPair.{w}} {f g : P ⟶ Q}
    (H : TopPair.Homotopy f g) (R : C) (n : ℕ) :
    SSetPair.homologyMap (toSSetPair.map f) R n =
      SSetPair.homologyMap (toSSetPair.map g) R n := by
  let F := toSSetPair ⋙ SSetPair.homologyFunctor R n
  have : IsIso (F.map (projection P)) := by
    have := quasiIso_pairProjection P R
    exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance
  have he : F.map (endpoint₀ P) = F.map (endpoint₁ P) := by
    apply (cancel_mono (F.map (projection P))).1
    rw [← F.map_comp, ← F.map_comp, endpoint₀_projection, endpoint₁_projection]
  let h : cylinder P ⟶ Q := TopPair.ofHom H.fst.h H.snd.h H.w.symm
  have h₀ : endpoint₀ P ≫ h = f :=
    MorphismProperty.Arrow.Hom.ext H.snd.ι₀_h H.fst.ι₀_h
  have h₁ : endpoint₁ P ≫ h = g :=
    MorphismProperty.Arrow.Hom.ext H.snd.ι₁_h H.fst.ι₁_h
  change F.map f = F.map g
  rw [← h₀, ← h₁, F.map_comp, F.map_comp, he]

end

end TopPair
