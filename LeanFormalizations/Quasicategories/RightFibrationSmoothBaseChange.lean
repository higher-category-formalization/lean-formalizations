module

public import LeanFormalizations.Quasicategories.RightFibrationDerivedSquare
public import LeanFormalizations.Quasicategories.SmoothVertexCriterion
import LeanFormalizations.Quasicategories.VertexFiberMapCriterion
import all LeanFormalizations.Quasicategories.SmoothVertexCriterion

/-!
# Smoothness from the component base-change transformation

The restricting leg controls Cisinski (4.4.8.6) and Corollary 4.4.9 (printed
p. 158, 30 July 2026). We use the right-anodyne test (4.4.4 iv), called
`smoothMaps` in the HTT convention. For the converse it suffices to evaluate
the mate on identity right fibrations over right-cofinal vertices.

Compare [Cisinski §4.4](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=174)
and [HTT 4.1.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=250).
The downstream Book statement is `isSmooth_iff_isIso_derivedBaseChangeMate`
in Chapter4/SmoothDerivedBaseChange.lean (49aa1561). Here the converse uses
the section-space cofinality criterion and pointwise detection on right
fibrations. Comparison with the contravariant model structure remains separate.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents

noncomputable section

variable {A' A B' B : SSet.{u}} {a : A' ⟶ A} {q : A' ⟶ B'} {p : A ⟶ B} {b : B' ⟶ B}

/-- The identity right fibration used to test the component of base change. -/
abbrev identityFibration (B : SSet.{u}) : RightFibrationCategory B :=
  ⟨Over.mk (𝟙 B), rightFibrations.id_mem _⟩

-- The pulled-back unit of the lower pushforward is right anodyne when
-- restriction along p preserves right anodynes. Both units have the same
-- source after transporting along the strict Cartesian comparison.
private theorem iso_at (sq : IsPullback a q p b) (hp : smoothMaps p)
    (F : RightFibrationCategory B') :
    IsIso ((pushforwardBaseChange sq.flip.w).app ((projection _).obj F)) := by
  obtain ⟨c, hc⟩ := exists_pushforwardComparison sq.flip F
  rw [pushforwardBaseChange_app sq.flip F c hc]
  apply isIso_projection_comparison _ (rightAnodyne_pushforwardUnit _ _) c
  rw [hc, Over.comp_left]
  have : IsIso (strictPostcompositionIso sq.flip F.obj).hom.left :=
    (Over.forget A).map_isIso (strictPostcompositionIso sq.flip F.obj).hom
  exact rightFibrations.llp.comp_mem (strictPostcompositionIso sq.flip F.obj).hom.left _
    (rightFibrations.llp.of_isIso (strictPostcompositionIso sq.flip F.obj).hom.left)
    (hp (pushforwardUnit b F) (rightAnodyne_pushforwardUnit b F))

/-- The component form of (4.4.8.6). Only the restricting map p has to
preserve right anodynes, and the postcomposition map b is arbitrary. -/
theorem isIso_derivedComponentBaseChange_flip (sq : IsPullback a q p b) (hp : smoothMaps p) :
    IsIso (derivedComponentBaseChange sq.flip.w) := by
  rw [derivedComponentBaseChange_eq]
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun F ↦ iso_at sq hp F)

variable {S : SSet.{u}}

private def toIdentity (F : RightFibrationCategory S) : F ⟶ identityFibration S :=
  ⟨Over.homMk F.obj.hom (Category.comp_id _)⟩

-- Test the structure map itself on strict fibers. The target is the
-- identity right fibration, even when S is not a quasicategory.
private theorem iso_toIdentity_iff (F : RightFibrationCategory S) :
    IsIso ((projection _).map (toIdentity F)) ↔ (monomorphisms SSet.{u}).rlp F.obj.hom :=
  (pointwiseEquivalences_iff_isIso_projection_map (toIdentity F)).symm.trans
    (rlp_monomorphisms_iff_vertexFiberMap_homotopyInverse F.obj.hom (𝟙 S) F.obj.hom
      (Category.comp_id _) F.property (rightFibrations.id_mem _)).symm

private theorem iso_over_trivial {F G : RightFibrationCategory S} (c : F ⟶ G)
    (hg : (monomorphisms SSet.{u}).rlp G.obj.hom) :
    IsIso ((projection _).map c) ↔ (monomorphisms SSet.{u}).rlp F.obj.hom := by
  have eq : c ≫ toIdentity G = toIdentity F :=
    InducedCategory.hom_ext (Over.OverMorphism.ext c.hom.w)
  have := (iso_toIdentity_iff G).2 hg
  rw [← isIso_comp_right_iff _ ((projection _).map (toIdentity G)), ← Functor.map_comp,
    eq, iso_toIdentity_iff]

private theorem trivial_pushforward_iff (p : A ⟶ B) (F : RightFibrationCategory A)
    [IsIso F.obj.hom] :
    (monomorphisms SSet.{u}).rlp (pushforwardObject p F).obj.hom ↔ IsRightCofinal p := by
  have h := isRightCofinal_comp_iff_of_rightAnodyne (rightAnodyne_pushforwardUnit p F)
    (pushforwardObject p F).obj.hom
  rw [(pushforwardUnit p F).w, Over.map_obj_hom] at h
  exact (Iff.intro isRightCofinal_of_rlp_monomorphisms
    (fun t ↦ t.rlp_of_rightFibrations (pushforwardObject p F).property)).trans
      (h.symm.trans (isRightCofinal_comp_iff_of_rightAnodyne
        (rightFibrations.llp.of_isIso F.obj.hom) p))

/-- If b is right-cofinal, the component of the mate at the identity of
its domain detects right-cofinality of a. No smoothness is required here. -/
theorem isIso_baseChange_identity_iff (sq : IsPullback a q p b) (hb : IsRightCofinal b) :
    IsIso ((derivedComponentBaseChange sq.flip.w).app ((projection _).obj (identityFibration B'))) ↔
      IsRightCofinal a := by
  let F := identityFibration B'
  have : IsIso F.obj.hom := inferInstanceAs (IsIso (𝟙 B'))
  have : IsIso ((pullbackOrdinary q).obj F).obj.hom := by
    change IsIso (pullback.snd (𝟙 B') q)
    infer_instance
  have h := (trivial_pushforward_iff b F).2 hb
  obtain ⟨c, hc⟩ := exists_pushforwardComparison sq.flip F
  rw [derivedComponentBaseChange_eq, pushforwardBaseChange_app sq.flip F c hc]
  exact (iso_over_trivial c ((monomorphisms SSet.{u}).rlp.of_isPullback
    (IsPullback.of_hasPullback (pushforwardObject b F).obj.hom p) h)).trans
      (trivial_pushforward_iff a ((pullbackOrdinary q).obj F))

/-- Test only identity objects over right-cofinal arrows after arbitrary base change. -/
theorem smoothMaps_iff_isIso_baseChange_identity (p : A ⟶ B) :
    smoothMaps p ↔
      ∀ {S T : SSet.{u}} {s : S ⟶ A} {t : T ⟶ B} {r : S ⟶ T}, IsPullback s r p t →
        ∀ {U V : SSet.{u}} {g : U ⟶ S} {h : U ⟶ V} {f : V ⟶ T}
          (sq : IsPullback g h r f), IsRightCofinal f →
            IsIso ((derivedComponentBaseChange sq.flip.w).app
              ((projection _).obj (identityFibration V))) := by
  constructor
  · intro hp S T s t r outer U V g h f sq hf
    exact (isIso_baseChange_identity_iff sq hf).2
      ((smoothMaps_iff_allBaseChanges_preserve_rightCofinal p).1 hp outer sq.flip hf)
  · intro test
    apply (smoothMaps_iff_allBaseChanges_preserve_rightCofinal p).2
    intro S T t s r outer V U f h g inner hf
    exact (isIso_baseChange_identity_iff inner.flip hf).1 (test outer inner.flip hf)

/-- The full component Beck–Chevalley criterion. Both Cartesian squares
are arbitrary, with no choice of pullback object built into the hypotheses. -/
theorem smoothMaps_iff_isIso_derivedComponentBaseChange (p : A ⟶ B) :
    smoothMaps p ↔
      ∀ {S T : SSet.{u}} {s : S ⟶ A} {t : T ⟶ B} {r : S ⟶ T}, IsPullback s r p t →
        ∀ {U V : SSet.{u}} {g : U ⟶ S} {h : U ⟶ V} {f : V ⟶ T}
          (sq : IsPullback g h r f), IsIso (derivedComponentBaseChange sq.flip.w) := by
  constructor
  · intro hp S T s t r outer U V g h f sq
    exact isIso_derivedComponentBaseChange_flip sq (smoothMaps_of_isPullback outer hp)
  · intro test
    apply (smoothMaps_iff_isIso_baseChange_identity p).2
    intro S T s t r outer U V g h f sq _
    have := test outer sq
    infer_instance

/-- Even among the right-cofinal arrows it suffices to test vertices.
The component is always evaluated on the identity of the standard point. -/
theorem smoothMaps_iff_isIso_baseChange_vertex (p : A ⟶ B) :
    smoothMaps p ↔
      ∀ {S T : SSet.{u}} {s : S ⟶ A} {t : T ⟶ B} {r : S ⟶ T}, IsPullback s r p t →
        ∀ {U : SSet.{u}} {g : U ⟶ S} {h : U ⟶ Δ[0]} {v : (Δ[0] : SSet.{u}) ⟶ T}
          (sq : IsPullback g h r v), IsRightCofinal v →
            IsIso ((derivedComponentBaseChange sq.flip.w).app
              ((projection _).obj (identityFibration Δ[0]))) := by
  constructor
  · intro hp S T s t r outer U g h v sq hv
    exact (smoothMaps_iff_isIso_baseChange_identity p).1 hp outer sq hv
  · intro test
    apply (smoothMaps_iff_preserves_cofinalVertices p).2
    intro s T v hv
    have sq := (pullbackMap_square p v).flip
    exact (isIso_baseChange_identity_iff sq hv).1
      (test (IsPullback.of_hasPullback T.hom p).flip sq hv)

end
end LeanFormalizations.Quasicategories.RightFibrationCategory
