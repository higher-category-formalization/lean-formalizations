/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.RelativeCubeHomologyClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative singular homology of a cube with a middle slab

The two restrictions to complementary quarters and halves are actual maps of pairs.
After enlarging the slab to either end of the cube, the inclusion is homotopic to the
restriction at the opposite end and the other restriction factors through the subspace.

Adapted from the Tau Ceti contributors' [pinch proof](
https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Homotopy/Hurewicz/Basic.lean).
-/

public section

open CategoryTheory Limits
open TopPair (toSSetPair)
open scoped unitInterval Topology

universe w

noncomputable section

/-- The ambient map of a morphism of topological pairs determines its subspace map. -/
theorem TopPair.hom_ext_fst {P Q : TopPair.{w}} {f g : P ⟶ Q}
    (h : TopPair.Hom.fst f = TopPair.Hom.fst g) : f = g := by
  apply MorphismProperty.Arrow.Hom.ext
  · ext z
    exact Q.isEmbedding_map.injective (by rw [TopPair.Hom.w_apply, TopPair.Hom.w_apply, h])
  · exact h

/-- A map of pairs factoring through the target subspace induces zero in relative homology. -/
theorem TopPair.integralHomologyMap_eq_zero_of_factor {P Q : TopPair.{w}} (f : P ⟶ Q)
    (l : P.fst ⟶ Q.snd) (hl : l ≫ Q.map = TopPair.Hom.fst f) (k : ℕ) :
    SSetPair.homologyMap (toSSetPair.map f) (AddCommGrpCat.of (ULift.{w} ℤ)) k = 0 := by
  let R := AddCommGrpCat.of (ULift.{w} ℤ)
  let D := TopPair.diag.obj Q.snd
  let g : P ⟶ D := TopPair.ofHom l (P.map ≫ l) (by
    change (P.map ≫ l) ≫ 𝟙 Q.snd = P.map ≫ l
    exact Category.comp_id _)
  let h : D ⟶ Q := TopPair.ofHom Q.map (𝟙 _) (by
    change 𝟙 Q.snd ≫ Q.map = 𝟙 Q.snd ≫ Q.map
    rfl)
  have hf : f = g ≫ h := TopPair.hom_ext_fst hl.symm
  let S := toSSetPair.obj D
  have : IsIso S.hom := by
    change IsIso (TopCat.toSSet.map (𝟙 Q.snd))
    infer_instance
  have hc : SSetPair.chainComplexMap (toSSetPair.map g) R = 0 :=
    (S.isZero_chainComplex R).eq_of_tgt _ _
  have hg : SSetPair.homologyMap (toSSetPair.map g) R k = 0 := by
    change HomologicalComplex.homologyMap (SSetPair.chainComplexMap (toSSetPair.map g) R) k = 0
    rw [hc, HomologicalComplex.homologyMap_zero]
  rw [hf, Functor.map_comp, SSetPair.homologyMap_comp, hg, zero_comp]

namespace Cube

variable {d : ℕ}

/-- The boundary of the cube enlarged by the middle slab along coordinate `i`. -/
abbrev slabPair (i : Fin d) : TopPair.{w} :=
  TopPair.ofSubset (X := (Cube.boundaryPair.{w} d).fst)
    {z | z.down ∈ Cube.boundary (Fin d) ∨ (1 / 4 : ℝ) ≤ z.down i ∧ (z.down i : ℝ) ≤ 1 / 2}

private def slabMap (i : Fin d) (φ : C((Cube.boundaryPair.{w} d).fst, (Cube.boundaryPair.{w} d).fst))
    (h : ∀ z : (Cube.boundaryPair.{w} d).snd, φ z.val ∈ ({z : (Cube.boundaryPair.{w} d).fst |
      z.down ∈ Cube.boundary (Fin d) ∨ (1 / 4 : ℝ) ≤ z.down i ∧
        (z.down i : ℝ) ≤ 1 / 2} : Set (Cube.boundaryPair.{w} d).fst)) : Cube.boundaryPair.{w} d ⟶ slabPair i :=
  TopPair.ofHom (TopCat.ofHom φ)
    (TopCat.ofHom ⟨fun z => ⟨φ z.val, h z⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩)
    (by ext z; rfl)

/-- The identity of the cube viewed as a map to the enlarged pair. -/
def toSlabPair (i : Fin d) : Cube.boundaryPair.{w} d ⟶ slabPair i :=
  slabMap i (ContinuousMap.id (Cube.boundaryPair.{w} d).fst) fun z => Or.inl z.property

private def stretch (i : Fin d) (φ : C(I, I)) : C((Cube.boundaryPair.{w} d).fst, (Cube.boundaryPair.{w} d).fst) :=
  ⟨fun z => ⟨Function.update z.down i (φ (z.down i))⟩,
    continuous_uliftUp.comp (continuous_uliftDown.update i
      (φ.continuous.comp ((continuous_apply i).comp continuous_uliftDown)))⟩

private def quarter : C(I, I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one ((t : ℝ) / 4),
    continuous_projIcc.comp (continuous_subtype_val.div_const 4)⟩

private def upperHalf : C(I, I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (((t : ℝ) + 1) / 2),
    continuous_projIcc.comp ((continuous_subtype_val.add continuous_const).div_const 2)⟩

private theorem quarter_value (t : I) : (quarter t : ℝ) = (t : ℝ) / 4 := by
  change (Set.projIcc 0 1 zero_le_one ((t : ℝ) / 4) : ℝ) = (t : ℝ) / 4
  rw [Set.projIcc_of_mem (zero_le_one' ℝ)
    (show (t : ℝ) / 4 ∈ Set.Icc 0 1 from
      ⟨by linarith [t.property.1], by linarith [t.property.2]⟩)]

private theorem upperHalf_value (t : I) : (upperHalf t : ℝ) = ((t : ℝ) + 1) / 2 := by
  change (Set.projIcc 0 1 zero_le_one (((t : ℝ) + 1) / 2) : ℝ) = ((t : ℝ) + 1) / 2
  rw [Set.projIcc_of_mem (zero_le_one' ℝ)
    (show ((t : ℝ) + 1) / 2 ∈ Set.Icc 0 1 from
      ⟨by linarith [t.property.1], by linarith [t.property.2]⟩)]

private theorem mapsTo_slab_stretch (i : Fin d) (φ : C(I, I))
    (hφ : ∀ t : I, t = 0 ∨ t = 1 →
      (φ t = 0 ∨ φ t = 1) ∨ (1 / 4 : ℝ) ≤ φ t ∧ (φ t : ℝ) ≤ 1 / 2)
    (z : (Cube.boundaryPair.{w} d).snd) :
    (stretch i φ z.val).down ∈ Cube.boundary (Fin d) ∨
      (1 / 4 : ℝ) ≤ (stretch i φ z.val).down i ∧ (stretch i φ z.val).down i ≤ (1 / 2 : ℝ) := by
  obtain ⟨j, hj⟩ := z.property
  change Function.update z.val.down i (φ (z.val.down i)) ∈ Cube.boundary (Fin d) ∨ _
  by_cases hji : j = i
  · subst j
    rcases hφ _ hj with h | h
    · exact Or.inl ⟨i, by simpa only [Function.update_self] using h⟩
    · right
      change (1 / 4 : ℝ) ≤ Function.update z.val.down i (φ (z.val.down i)) i ∧
        (Function.update z.val.down i (φ (z.val.down i)) i : ℝ) ≤ 1 / 2
      rwa [Function.update_self]
  · exact Or.inl ⟨j, by rwa [Function.update_of_ne hji]⟩

/-- The first quarter of the cube as a map to the enlarged pair. -/
def quarterToSlabPair (i : Fin d) : Cube.boundaryPair.{w} d ⟶ slabPair i :=
  slabMap i (stretch i quarter) (mapsTo_slab_stretch i quarter (by
    rintro t (rfl | rfl)
    · exact Or.inl (Or.inl (Subtype.ext (by rw [quarter_value]; norm_num)))
    · right
      rw [quarter_value, Set.Icc.coe_one]
      constructor <;> norm_num))

/-- The upper half of the cube as a map to the enlarged pair. -/
def upperHalfToSlabPair (i : Fin d) : Cube.boundaryPair.{w} d ⟶ slabPair i :=
  slabMap i (stretch i upperHalf) (mapsTo_slab_stretch i upperHalf (by
    rintro t (rfl | rfl)
    · right
      rw [upperHalf_value, Set.Icc.coe_zero]
      constructor <;> norm_num
    · exact Or.inl (Or.inr (Subtype.ext (by rw [upperHalf_value]; norm_num)))))

@[simp]
theorem toSlabPair_fst_apply (i : Fin d) (z : (boundaryPair.{w} d).fst) :
    TopPair.Hom.fst (toSlabPair i) z = z := by
  rfl

theorem quarterToSlabPair_fst_apply (i : Fin d) (z : (boundaryPair.{w} d).fst) :
    TopPair.Hom.fst (quarterToSlabPair i) z =
      ULift.up (Function.update z.down i (Set.projIcc 0 1 zero_le_one (z.down i / 4))) := by
  rfl

theorem upperHalfToSlabPair_fst_apply (i : Fin d) (z : (boundaryPair.{w} d).fst) :
    TopPair.Hom.fst (upperHalfToSlabPair i) z =
      ULift.up (Function.update z.down i (Set.projIcc 0 1 zero_le_one ((z.down i + 1) / 2))) := by
  rfl

end Cube

namespace Cube

/-- The equation needed of an orientation in the homology of the universal slab pair. -/
@[expose] def integralPinchClass {d : ℕ} (i : Fin d)
    (z : (toSSetPair.obj (Cube.boundaryPair.{w} d)).homology (C := AddCommGrpCat.{w}) (AddCommGrpCat.of (ULift.{w} ℤ)) d) : Prop :=
  SSetPair.homologyMap (toSSetPair.map (toSlabPair i)) (AddCommGrpCat.of (ULift.{w} ℤ)) d z =
    SSetPair.homologyMap (toSSetPair.map (quarterToSlabPair i)) (AddCommGrpCat.of (ULift.{w} ℤ)) d z +
      SSetPair.homologyMap (toSSetPair.map (upperHalfToSlabPair i)) (AddCommGrpCat.of (ULift.{w} ℤ)) d z

end Cube

namespace Cube

variable {d : ℕ}

/-- Enlarge the boundary by all points from the first cut to the upper face. -/
abbrev upperSlabPair (i : Fin d) : TopPair.{w} :=
  TopPair.ofSubset (X := (boundaryPair.{w} d).fst)
    {z | z.down ∈ Cube.boundary (Fin d) ∨ (1 / 4 : ℝ) ≤ z.down i}

/-- Enlarge the boundary by all points from the lower face to the second cut. -/
abbrev lowerSlabPair (i : Fin d) : TopPair.{w} :=
  TopPair.ofSubset (X := (boundaryPair.{w} d).fst)
    {z | z.down ∈ Cube.boundary (Fin d) ∨ (z.down i : ℝ) ≤ 1 / 2}

/-- Enlarge the middle slab towards the upper face. -/
def slabToUpper (i : Fin d) : slabPair.{w} i ⟶ upperSlabPair i :=
  TopPair.ofHom (𝟙 _)
    (TopCat.ofHom ⟨fun z => ⟨z.val, z.property.imp id And.left⟩,
      continuous_subtype_val.subtype_mk _⟩) (by ext z; rfl)

/-- Enlarge the middle slab towards the lower face. -/
def slabToLower (i : Fin d) : slabPair.{w} i ⟶ lowerSlabPair i :=
  TopPair.ofHom (𝟙 _)
    (TopCat.ofHom ⟨fun z => ⟨z.val, z.property.imp id And.right⟩,
      continuous_subtype_val.subtype_mk _⟩) (by ext z; rfl)

private def stretchHomotopy (i : Fin d) (φ : C(I, I)) :
    (ContinuousMap.id (boundaryPair.{w} d).fst).Homotopy (stretch i φ) where
  toFun z := ⟨Function.update z.2.down i
    (Set.Icc.convexComb (z.2.down i) (φ (z.2.down i)) z.1)⟩
  continuous_toFun := by
    have h : Continuous fun z : I × (boundaryPair.{w} d).fst => z.2.down i :=
      (continuous_apply i).comp (continuous_uliftDown.comp continuous_snd)
    exact continuous_uliftUp.comp ((continuous_uliftDown.comp continuous_snd).update i
      (Set.Icc.continuous_convexComb_prod.comp
        (h.prodMk ((φ.continuous.comp h).prodMk continuous_fst))))
  map_zero_left z := ULift.ext (by simp)
  map_one_left z := ULift.ext (by
    change Function.update z.down i (Set.Icc.convexComb (z.down i) (φ (z.down i)) 1) =
      Function.update z.down i (φ (z.down i))
    rw [Set.Icc.convexComb_one])

private theorem stretchHomotopy_boundary (i : Fin d) (φ : C(I, I))
    (z : (boundaryPair.{w} d).snd) (r : I) :
    (stretchHomotopy i φ (r, z.val)).down ∈ Cube.boundary (Fin d) ∨
      z.val.down i = 0 ∨ z.val.down i = 1 := by
  obtain ⟨j, hj⟩ := z.property
  by_cases hji : j = i
  · exact Or.inr (hji ▸ hj)
  · left
    refine ⟨j, ?_⟩
    change Function.update z.val.down i _ j = 0 ∨ Function.update z.val.down i _ j = 1
    rwa [Function.update_of_ne hji]

private def subsetHomotopy {B : Set (boundaryPair.{w} d).fst}
    {f g : boundaryPair.{w} d ⟶ TopPair.ofSubset B}
    (F : TopCat.Homotopy (TopPair.Hom.fst f) (TopPair.Hom.fst g))
    (hF : ∀ r : I, ∀ z : (boundaryPair.{w} d).snd, F (r, z.val) ∈ B) :
    TopPair.Homotopy f g where
  fst := F
  snd :=
    { toFun := fun z => ⟨F (z.1, z.2.val), hF _ _⟩
      continuous_toFun := by
        let D := boundaryPair.{w} d
        have hc : Continuous (fun z : I × D.snd => (z.1, D.map z.2)) :=
          continuous_fst.prodMk (D.map.hom.continuous.comp continuous_snd)
        exact (F.continuous.comp hc).subtype_mk _
      map_zero_left := fun z => Subtype.ext
        ((F.apply_zero z.val).trans (TopPair.Hom.w_apply f z).symm)
      map_one_left := fun z => Subtype.ext
        ((F.apply_one z.val).trans (TopPair.Hom.w_apply g z).symm) }
  w := by ext z; rfl

private def toUpperHomotopy (i : Fin d) :
    TopPair.Homotopy (toSlabPair.{w} i ≫ slabToUpper i)
      (quarterToSlabPair i ≫ slabToUpper i) := by
  refine subsetHomotopy (stretchHomotopy i quarter) fun r z => ?_
  rcases stretchHomotopy_boundary i quarter z r with h | hz | hz
  · exact Or.inl h
  · refine Or.inl ⟨i, Or.inl (Subtype.ext ?_)⟩
    change (Function.update z.val.down i _ i : ℝ) = 0
    rw [Function.update_self, Set.Icc.coe_convexComb, quarter_value, hz, Set.Icc.coe_zero]
    ring
  · right
    change (1 / 4 : ℝ) ≤ Function.update z.val.down i _ i
    rw [Function.update_self, Set.Icc.coe_convexComb, quarter_value, hz, Set.Icc.coe_one]
    linarith [r.property.2]

private def toLowerHomotopy (i : Fin d) :
    TopPair.Homotopy (toSlabPair.{w} i ≫ slabToLower i)
      (upperHalfToSlabPair i ≫ slabToLower i) := by
  refine subsetHomotopy (stretchHomotopy i upperHalf) fun r z => ?_
  rcases stretchHomotopy_boundary i upperHalf z r with h | hz | hz
  · exact Or.inl h
  · right
    change (Function.update z.val.down i _ i : ℝ) ≤ 1 / 2
    rw [Function.update_self, Set.Icc.coe_convexComb, upperHalf_value, hz, Set.Icc.coe_zero]
    linarith [r.property.2]
  · refine Or.inl ⟨i, Or.inr (Subtype.ext ?_)⟩
    change (Function.update z.val.down i _ i : ℝ) = 1
    rw [Function.update_self, Set.Icc.coe_convexComb, upperHalf_value, hz, Set.Icc.coe_one]
    ring

private theorem upperHalfToUpper_eq_zero (i : Fin d) :
    SSetPair.homologyMap (toSSetPair.map (upperHalfToSlabPair.{w} i ≫ slabToUpper i))
      (AddCommGrpCat.of (ULift.{w} ℤ)) d = 0 := by
  let l : (boundaryPair.{w} d).fst ⟶ (upperSlabPair.{w} i).snd :=
    TopCat.ofHom ⟨fun z => ⟨stretch i upperHalf z, Or.inr (by
      change (1 / 4 : ℝ) ≤ Function.update z.down i _ i
      rw [Function.update_self, upperHalf_value]
      linarith [(z.down i).property.1])⟩, (stretch i upperHalf).continuous.subtype_mk _⟩
  exact TopPair.integralHomologyMap_eq_zero_of_factor _ l rfl d

private theorem quarterToLower_eq_zero (i : Fin d) :
    SSetPair.homologyMap (toSSetPair.map (quarterToSlabPair.{w} i ≫ slabToLower i))
      (AddCommGrpCat.of (ULift.{w} ℤ)) d = 0 := by
  let l : (boundaryPair.{w} d).fst ⟶ (lowerSlabPair.{w} i).snd :=
    TopCat.ofHom ⟨fun z => ⟨stretch i quarter z, Or.inr (by
      change (Function.update z.down i _ i : ℝ) ≤ 1 / 2
      rw [Function.update_self, quarter_value]
      linarith [(z.down i).property.2])⟩, (stretch i quarter).continuous.subtype_mk _⟩
  exact TopPair.integralHomologyMap_eq_zero_of_factor _ l rfl d

/-- The two projections imply the pinch identity once they jointly detect relative
homology classes of the middle slab pair. -/
theorem integralPinchClass_of_jointly_injective (i : Fin d)
    (h : Function.Injective
      (fun x : (toSSetPair.obj (slabPair.{w} i)).homology (C := AddCommGrpCat.{w}) (AddCommGrpCat.of (ULift.{w} ℤ)) d =>
        (SSetPair.homologyMap (toSSetPair.map (slabToUpper i))
            (AddCommGrpCat.of (ULift.{w} ℤ)) d x,
         SSetPair.homologyMap (toSSetPair.map (slabToLower i))
            (AddCommGrpCat.of (ULift.{w} ℤ)) d x)))
    (z : (toSSetPair.obj (boundaryPair.{w} d)).homology (C := AddCommGrpCat.{w}) (AddCommGrpCat.of (ULift.{w} ℤ)) d) :
    integralPinchClass i z := by
  unfold integralPinchClass
  apply h
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [map_add]
    simp only [← ConcreteCategory.comp_apply, ← SSetPair.homologyMap_comp, ← Functor.map_comp]
    rw [(toUpperHomotopy i).congr_singularHomologyMap, upperHalfToUpper_eq_zero]
    exact (add_zero _).symm
  · dsimp only
    rw [map_add]
    simp only [← ConcreteCategory.comp_apply, ← SSetPair.homologyMap_comp, ← Functor.map_comp]
    rw [(toLowerHomotopy i).congr_singularHomologyMap, quarterToLower_eq_zero]
    exact (zero_add _).symm

end Cube

namespace Cube

/-- The upper restriction takes the zero endpoint to the cut at one half. -/
example :
    (TopPair.Hom.fst (upperHalfToSlabPair.{0} (0 : Fin 1))
      (ULift.up (fun _ => (0 : I)))).down 0 ≠ 0 := by
  let t : (boundaryPair.{0} 1).fst := ULift.up (fun _ => 0)
  change (TopPair.Hom.fst (upperHalfToSlabPair.{0} (0 : Fin 1)) t).down 0 ≠ 0
  rw [upperHalfToSlabPair_fst_apply]
  change Function.update (fun _ : Fin 1 => (0 : I)) 0
    (Set.projIcc 0 1 zero_le_one ((0 + 1) / 2 : ℝ)) 0 ≠ 0
  rw [Function.update_self, zero_add]
  intro h
  have e : (Set.projIcc 0 1 zero_le_one (1 / 2 : ℝ) : ℝ) = 0 :=
    congrArg Subtype.val h
  rw [Set.projIcc_of_mem (zero_le_one' ℝ)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 from ⟨by norm_num, by norm_num⟩)] at e
  norm_num at e

end Cube
