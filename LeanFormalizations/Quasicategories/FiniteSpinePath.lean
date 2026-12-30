module

public import LeanFormalizations.Quasicategories.SimplexCoordinatesRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Maps from the finite simplicial spine

A map from the spine of a positive-dimensional standard simplex is determined by its
consecutive edges. Conversely, any path gives a map from this spine. The overlap
of two different consecutive edges has only a common endpoint when it is nonempty.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet SimplexCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.SimplexCoordinate

/-- The path of original vertices and consecutive edges in the actual spine. -/
@[expose]
def spinePath (n : ℕ) : (spineSubcomplex.{u} n : SSet.{u}).Path n := by
  let h := (spine_le_iff (spineSubcomplex.{u} n)).1 le_rfl
  exact {
    vertex := fun i ↦ ⟨_, h.vertices i⟩
    arrow := fun i ↦ ⟨_, h.steps i⟩
    arrow_src := fun i ↦ Subtype.ext ((stdSimplex.spineId n).arrow_src i)
    arrow_tgt := fun i ↦ Subtype.ext ((stdSimplex.spineId n).arrow_tgt i) }

@[simp]
theorem spinePath_vertex_coe (n : ℕ) (i : Fin (n + 1)) :
    ((spinePath.{u} n).vertex i).val = stdSimplex.obj₀Equiv.symm i := rfl

@[simp]
theorem spinePath_arrow_coe (n : ℕ) (i : Fin n) :
    ((spinePath.{u} n).arrow i).val = stdSimplex.objEquiv.symm (mkOfSucc i) := rfl

/-- The source of the actual edge of the spine is its original initial vertex. -/
theorem spinePath_arrow_source (n : ℕ) (i : Fin n) :
    stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm ((spinePath.{u} n).arrow i) =
      SSet.yonedaEquiv.symm ((spinePath.{u} n).vertex i.castSucc) := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.Path.arrow_src]

/-- The target of the actual edge of the spine is its original terminal vertex. -/
theorem spinePath_arrow_target (n : ℕ) (i : Fin n) :
    stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm ((spinePath.{u} n).arrow i) =
      SSet.yonedaEquiv.symm ((spinePath.{u} n).vertex i.succ) := by
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, SSet.Path.arrow_tgt]

private abbrev edgeFace {n : ℕ} (i : Fin n) : (Δ[n] : SSet.{u}).Subcomplex :=
  stdSimplex.face {i.castSucc, i.succ}

private lemma mkOfSucc_val {n : ℕ} (i : Fin n) (k : Fin 2) :
    ((mkOfSucc i).toOrderHom k).val = i.val + k.val := by
  fin_cases k <;> rfl

private noncomputable abbrev edgeFaceIso {n : ℕ} (i : Fin n) :
    Δ[1] ≅ (edgeFace.{u} i : SSet.{u}) :=
  stdSimplex.facePairIso i.castSucc i.succ (Fin.castSucc_lt_succ)

private theorem edgeFaceIso_hom_comp_ι {n : ℕ} (i : Fin n) :
    (edgeFaceIso.{u} i).hom ≫ (edgeFace i).ι = stdSimplex.map (mkOfSucc i) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map]
  apply stdSimplex.ext
  intro k
  fin_cases k <;> rfl

private theorem path_compat_of_lt {X : SSet.{u}} {n : ℕ} (p : X.Path n)
    {i j : Fin n} (hij : i < j) {d : SimplexCategory} (a b : d ⟶ ⦋1⦌)
    (h : a ≫ mkOfSucc i = b ≫ mkOfSucc j) :
    X.map a.op (p.arrow i) = X.map b.op (p.arrow j) := by
  have hval (k : Fin (d.len + 1)) : i.val + (a.toOrderHom k).val =
      j.val + (b.toOrderHom k).val := by
    simpa only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, mkOfSucc_val]
      using congrArg Fin.val (congr_toOrderHom_apply h k)
  have ha_bound (k : Fin (d.len + 1)) : (a.toOrderHom k).val < 2 :=
    (a.toOrderHom k).isLt
  have hb_bound (k : Fin (d.len + 1)) : (b.toOrderHom k).val < 2 :=
    (b.toOrderHom k).isLt
  have hi : j.val = i.val + 1 := by
    have := hval 0
    have := ha_bound 0
    omega
  let projection := SimplexCategory.const d ⦋0⦌ 0
  have ha : a = projection ≫ SimplexCategory.δ 0 := by
    ext k
    have := hval k
    have := ha_bound k
    have := hb_bound k
    change (a.toOrderHom k).val = 1
    omega
  have hb : b = projection ≫ SimplexCategory.δ 1 := by
    ext k
    have := hval k
    have := ha_bound k
    have := hb_bound k
    change (b.toOrderHom k).val = 0
    omega
  have hv : i.succ = j.castSucc := Fin.ext hi.symm
  rw [ha, hb, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  change X.map projection.op (X.δ 0 (p.arrow i)) =
    X.map projection.op (X.δ 1 (p.arrow j))
  rw [p.arrow_tgt, p.arrow_src, hv]

private theorem path_compat {X : SSet.{u}} {n : ℕ} (p : X.Path n)
    {i j : Fin n} {d : SimplexCategory} (a b : d ⟶ ⦋1⦌)
    (h : a ≫ mkOfSucc i = b ≫ mkOfSucc j) :
    X.map a.op (p.arrow i) = X.map b.op (p.arrow j) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact path_compat_of_lt p hij a b h
  · have hab : a = b := by
      ext k
      have hh := congrArg Fin.val (congr_toOrderHom_apply h k)
      simp only [comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply, mkOfSucc_val] at hh
      omega
    rw [hab]
  · exact (path_compat_of_lt p hji b a h.symm).symm

private theorem spineDiagram (n : ℕ) :
    Subcomplex.MulticoequalizerDiagram (spineSubcomplex (n + 1))
      (edgeFace.{u} (n := n + 1)) (fun i j ↦ edgeFace i ⊓ edgeFace j) where
  iSup_eq := (spine_succ_eq n).symm
  eq_inf _ _ := rfl

private noncomputable def pathLeg {X : SSet.{u}} {n : ℕ} (p : X.Path n) (i : Fin n) :
    (edgeFace.{u} i : SSet.{u}) ⟶ X :=
  (edgeFaceIso i).inv ≫ SSet.yonedaEquiv.symm (p.arrow i)

private theorem pathLeg_compat {X : SSet.{u}} {n : ℕ} (p : X.Path n) (i j : Fin n) :
    Subcomplex.homOfLE (inf_le_left : edgeFace i ⊓ edgeFace j ≤ edgeFace i) ≫ pathLeg p i =
      Subcomplex.homOfLE (inf_le_right : edgeFace i ⊓ edgeFace j ≤ edgeFace j) ≫ pathLeg p j := by
  ext d : 1
  apply ConcreteCategory.hom_ext
  intro x
  let xi : (edgeFace.{u} i : SSet.{u}).obj d := ⟨x.val, x.property.1⟩
  let xj : (edgeFace.{u} j : SSet.{u}).obj d := ⟨x.val, x.property.2⟩
  let a := stdSimplex.objEquiv ((edgeFaceIso i).inv.app d xi)
  let b := stdSimplex.objEquiv ((edgeFaceIso j).inv.app d xj)
  change X.map a.op (p.arrow i) = X.map b.op (p.arrow j)
  apply path_compat p
  apply stdSimplex.objEquiv.symm.injective
  rw [stdSimplex.objEquiv_symm_comp, stdSimplex.objEquiv_symm_comp]
  dsimp only [a, b]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hi := ConcreteCategory.congr_hom (NatTrans.congr_app (edgeFaceIso i).inv_hom_id d) xi
  have hj := ConcreteCategory.congr_hom (NatTrans.congr_app (edgeFaceIso j).inv_hom_id d) xj
  have hιi := ConcreteCategory.congr_hom
    (NatTrans.congr_app (edgeFaceIso_hom_comp_ι i) d) ((edgeFaceIso i).inv.app d xi)
  have hιj := ConcreteCategory.congr_hom
    (NatTrans.congr_app (edgeFaceIso_hom_comp_ι j) d) ((edgeFaceIso j).inv.app d xj)
  exact (hιi.symm.trans (congrArg Subtype.val hi)).trans
    ((hιj.symm.trans (congrArg Subtype.val hj)).symm)

private noncomputable def gluePath {X : SSet.{u}} {n : ℕ} (p : X.Path (n + 1)) :
    (spineSubcomplex.{u} (n + 1) : SSet.{u}) ⟶ X :=
  Multicofork.IsColimit.desc (spineDiagram n).isColimit (pathLeg p)
    (fun ⟨i, j⟩ ↦ pathLeg_compat p i j)

private abbrev faceToSpine {n : ℕ} (i : Fin (n + 1)) :
    (edgeFace.{u} i : SSet.{u}) ⟶ (spineSubcomplex.{u} (n + 1) : SSet.{u}) :=
  Subcomplex.homOfLE (by rw [spine_succ_eq]; exact le_iSup edgeFace i)

private theorem faceToSpine_gluePath {X : SSet.{u}} {n : ℕ} (p : X.Path (n + 1))
    (i : Fin (n + 1)) : faceToSpine i ≫ gluePath p = pathLeg p i :=
  Multicofork.IsColimit.fac (spineDiagram n).isColimit _ _ i

private theorem faceToSpine_yoneda {n : ℕ} (i : Fin (n + 1)) :
    (edgeFaceIso.{u} i).hom ≫ faceToSpine i =
      SSet.yonedaEquiv.symm ((spinePath.{u} (n + 1)).arrow i) := by
  apply (cancel_mono (spineSubcomplex (n + 1)).ι).1
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm _), Equiv.apply_symm_apply]
  change SSet.yonedaEquiv ((edgeFaceIso i).hom ≫ (edgeFace i).ι) = _
  rw [edgeFaceIso_hom_comp_ι, SSet.yonedaEquiv_map]
  rfl

private theorem spinePath_map_gluePath {X : SSet.{u}} {n : ℕ} (p : X.Path (n + 1)) :
    (spinePath (n + 1)).map (gluePath p) = p := by
  apply SSet.Path.ext'
  intro i
  rw [SSet.Path.map_arrow, ← Equiv.apply_symm_apply SSet.yonedaEquiv
    ((spinePath (n + 1)).arrow i), ← SSet.yonedaEquiv_comp, ← faceToSpine_yoneda,
    Category.assoc, faceToSpine_gluePath]
  simp [pathLeg]

private theorem spinePath_map_injective {X : SSet.{u}} (n : ℕ) :
    Function.Injective (fun f : (spineSubcomplex (n + 1) : SSet.{u}) ⟶ X ↦
      (spinePath (n + 1)).map f) := by
  intro f g h
  apply Multicofork.IsColimit.hom_ext (spineDiagram n).isColimit
  intro i
  change faceToSpine i ≫ f = faceToSpine i ≫ g
  apply (cancel_epi (edgeFaceIso i).hom).1
  show (edgeFaceIso i).hom ≫ (faceToSpine i ≫ f) =
    (edgeFaceIso i).hom ≫ (faceToSpine i ≫ g)
  simp only [← Category.assoc]
  rw [faceToSpine_yoneda i]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact congrArg (fun p : X.Path (n + 1) ↦ p.arrow i) h

/-- Restriction to the original vertices and consecutive edges is a bijection
from maps on the actual positive-dimensional spine to paths. -/
noncomputable def spinePathEquiv (n : ℕ) (X : SSet.{u}) :
    ((spineSubcomplex (n + 1) : SSet.{u}) ⟶ X) ≃ X.Path (n + 1) where
  toFun f := (spinePath (n + 1)).map f
  invFun := gluePath
  left_inv f := spinePath_map_injective n (spinePath_map_gluePath ((spinePath (n + 1)).map f))
  right_inv := spinePath_map_gluePath

@[simp]
theorem spinePathEquiv_apply_vertex {n : ℕ} {X : SSet.{u}}
    (f : (spineSubcomplex (n + 1) : SSet.{u}) ⟶ X) (i : Fin (n + 2)) :
    (spinePathEquiv n X f).vertex i = f.app (op ⦋0⦌) ((spinePath (n + 1)).vertex i) := by
  unfold spinePathEquiv
  rfl

theorem spinePathEquiv_apply_arrow {n : ℕ} {X : SSet.{u}}
    (f : (spineSubcomplex (n + 1) : SSet.{u}) ⟶ X) (i : Fin (n + 1)) :
    (spinePathEquiv n X f).arrow i =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ≫ f) := by
  simp [spinePathEquiv, SSet.yonedaEquiv_comp]

/-- Gluing recovers each actual edge map. -/
theorem spinePathEquiv_symm_edge {n : ℕ} {X : SSet.{u}} (p : X.Path (n + 1))
    (i : Fin (n + 1)) :
    SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ≫ (spinePathEquiv n X).symm p =
      SSet.yonedaEquiv.symm (p.arrow i) := by
  apply SSet.yonedaEquiv.injective
  rw [← spinePathEquiv_apply_arrow, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The path equivalence commutes with postcomposition in the target. -/
theorem spinePathEquiv_natural {n : ℕ} {X Y : SSet.{u}}
    (f : (spineSubcomplex (n + 1) : SSet.{u}) ⟶ X) (g : X ⟶ Y) :
    spinePathEquiv n Y (f ≫ g) = (spinePathEquiv n X f).map g := by
  unfold spinePathEquiv
  apply SSet.Path.ext'
  intro i
  rfl

end LeanFormalizations.Quasicategories.SimplexCoordinate
