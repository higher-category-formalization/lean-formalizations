module

public import LeanFormalizations.Topology.RelativeCubeHomologyClass
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Module.NatInt

/-!
# Relative Hurewicz classes and cube representatives

The integral class map is surjective exactly when every homology element is the image
of the chosen orientation under the actual pair map of a based relative cube. The
orientation isomorphism also controls images of arbitrary cube-pair classes and
changes of orientation.
-/

@[expose] public section

open CategoryTheory

universe u

namespace RelHomotopySet

open TopPair (toSSetPair)

variable {n : ℕ} {X : BasedTopPair.{u}}

/-- Surjectivity of the integral class map supplies representatives by actual maps of pairs. -/
theorem surjective_integralHomologyClass_iff
    (z : (toSSetPair.obj (Cube.boundaryPair.{u} (n + 1))).homology (C := AddCommGrpCat.{u})
      (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)) :
    Function.Surjective (integralHomologyClass (X := X) z) ↔
      ∀ y : (toSSetPair.obj X.pair).homology (C := AddCommGrpCat.{u})
          (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1),
        ∃ p : RelGenLoop (Fin n) X,
          SSetPair.homologyMap (C := AddCommGrpCat.{u})
            (toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom p))
            (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1) z = y := by
  constructor
  · intro h y
    obtain ⟨a, ha⟩ := h y
    obtain ⟨p, rfl⟩ := mk_surjective a
    exact ⟨p, (integralHomologyClass_mk z p).symm.trans ha⟩
  · intro h y
    obtain ⟨p, hp⟩ := h y
    exact ⟨mk p, (integralHomologyClass_mk z p).trans hp⟩

/-- A homotopy from a based cube to a map of the full-boundary pair identifies their
images of a chosen integral orientation. -/
theorem integralHomologyClass_mk_eq_of_homotopic
    (z : (toSSetPair.obj (Cube.boundaryPair.{u} (n + 1))).homology (C := AddCommGrpCat.{u})
      (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1))
    (p : RelGenLoop (Fin n) X) {q : Cube.boundaryPair.{u} (n + 1) ⟶ X.pair}
    (h : TopPair.Homotopic (RelGenLoop.toCubeBoundaryPairHom p) q) :
    integralHomologyClass z (mk p) =
      SSetPair.homologyMap (C := AddCommGrpCat.{u}) (toSSetPair.map q) (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1) z := by
  obtain ⟨H⟩ := h
  rw [integralHomologyClass_mk, H.congr_singularHomologyMap]

private theorem liftedInt_hom_apply {G : AddCommGrpCat.{u}}
    (f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ G) (k : ℤ) :
    f (ULift.up k) = k • f (ULift.up 1) := by
  have hk : (ULift.up k : ULift.{u} ℤ) = k • ULift.up 1 := by
    apply ULift.ext
    change k = k * 1
    exact (mul_one k).symm
  exact (congrArg (fun x => f x) hk).trans (map_zsmul f.hom _ _)

/-- Every class of the oriented cube pair maps under a pair map homotopic to a based
cube to an integer multiple of that cube's integral class. -/
theorem exists_zsmul_integralHomologyClass_mk_eq_of_homotopic
    (e : AddCommGrpCat.of (ULift.{u} ℤ) ≅
      (toSSetPair.obj (Cube.boundaryPair.{u} (n + 1))).homology (C := AddCommGrpCat.{u})
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1))
    (p : RelGenLoop (Fin n) X) {q : Cube.boundaryPair.{u} (n + 1) ⟶ X.pair}
    (h : TopPair.Homotopic (RelGenLoop.toCubeBoundaryPairHom p) q)
    (z : (toSSetPair.obj (Cube.boundaryPair.{u} (n + 1))).homology (C := AddCommGrpCat.{u})
      (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)) :
    ∃ k : ℤ, k • integralHomologyClass (e.hom (ULift.up 1)) (mk p) =
      SSetPair.homologyMap (C := AddCommGrpCat.{u}) (toSSetPair.map q) (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1) z := by
  let f := SSetPair.homologyMap (C := AddCommGrpCat.{u}) (toSSetPair.map q)
    (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)
  refine ⟨(e.inv z).down, ?_⟩
  rw [integralHomologyClass_mk_eq_of_homotopic _ p h]
  change (e.inv z).down • f (e.hom (ULift.up 1)) = f z
  rw [← map_zsmul f.hom, ← liftedInt_hom_apply]
  exact congrArg (fun x => f x) (e.inv_hom_id_apply z)

private theorem exists_unit_zsmul_of_orientation {G : AddCommGrpCat.{u}}
    (e e' : AddCommGrpCat.of (ULift.{u} ℤ) ≅ G) :
    ∃ a : ℤˣ, e'.hom (ULift.up 1) = (a : ℤ) • e.hom (ULift.up 1) := by
  let a := (e.inv (e'.hom (ULift.up 1))).down
  let b := (e'.inv (e.hom (ULift.up 1))).down
  have ha : a • e.hom (ULift.up 1) = e'.hom (ULift.up 1) := by
    rw [← liftedInt_hom_apply]
    exact e.inv_hom_id_apply _
  have hb : b • e'.hom (ULift.up 1) = e.hom (ULift.up 1) := by
    rw [← liftedInt_hom_apply]
    exact e'.inv_hom_id_apply _
  have hab : e.hom (ULift.up (b * a)) = e.hom (ULift.up 1) := by
    rw [liftedInt_hom_apply, mul_zsmul, ha, hb]
  have hba : b * a = 1 := by
    have h := congrArg (fun x => (e.inv x).down) hab
    simpa only [Iso.hom_inv_id_apply] using h
  exact ⟨⟨a, b, (mul_comm a b).trans hba, hba⟩, ha.symm⟩

/-- Changing the orientation of the full-boundary pair multiplies every integral
relative cube class by the same integral unit. -/
theorem integralHomologyClass_orientation_change
    (e e' : AddCommGrpCat.of (ULift.{u} ℤ) ≅
      (toSSetPair.obj (Cube.boundaryPair.{u} (n + 1))).homology (C := AddCommGrpCat.{u})
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)) :
    ∃ a : ℤˣ, ∀ p : RelHomotopySet (Fin n) X,
      integralHomologyClass (e'.hom (ULift.up 1)) p =
        (a : ℤ) • integralHomologyClass (e.hom (ULift.up 1)) p := by
  obtain ⟨a, ha⟩ := exists_unit_zsmul_of_orientation e e'
  refine ⟨a, fun p => ?_⟩
  obtain ⟨q, rfl⟩ := mk_surjective p
  simp only [integralHomologyClass_mk, ha]
  exact map_zsmul (SSetPair.homologyMap (C := AddCommGrpCat.{u}) (toSSetPair.map (RelGenLoop.toCubeBoundaryPairHom q))
    (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)).hom _ _

/-- Surjectivity of the integral relative cube class map is independent of orientation. -/
theorem surjective_integralHomologyClass_iff_of_orientation
    (e e' : AddCommGrpCat.of (ULift.{u} ℤ) ≅
      (toSSetPair.obj (Cube.boundaryPair.{u} (n + 1))).homology (C := AddCommGrpCat.{u})
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)) :
    Function.Surjective (integralHomologyClass (X := X) (e.hom (ULift.up 1))) ↔
      Function.Surjective (integralHomologyClass (X := X) (e'.hom (ULift.up 1))) := by
  obtain ⟨a, ha⟩ := integralHomologyClass_orientation_change (X := X) e e'
  let shift : Equiv.Perm ((toSSetPair.obj X.pair).homology (C := AddCommGrpCat.{u})
      (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 1)) := MulAction.toPerm a
  have he : integralHomologyClass (X := X) (e'.hom (ULift.up 1)) =
      shift ∘ integralHomologyClass (e.hom (ULift.up 1)) := funext ha
  rw [he]
  exact (Equiv.comp_surjective _ shift).symm

end RelHomotopySet
