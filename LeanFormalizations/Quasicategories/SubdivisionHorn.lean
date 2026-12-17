module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Data.Finset.Preimage

/-!
# Subdivided horns

A simplex of the subdivision of a standard simplex is a nested chain of nonempty subsets.
We identify the actual subdivision of a horn with the subcomplex of chains contained
in one of its retained facets. The same construction identifies the subdivided boundary.

Subdivision preserves the colimit presentation by facets and pairwise intersections.
On each face the comparison is the direct image of chains along its ordinal embedding.
When two representatives have the same image, the common chain lifts to their
intersection, proving injectivity on the subdivision of the union.

This is the comparison used in the subdivision argument
of [Jardine, *Simplicial approximation*, Lemmas 4.1 and 6.4]
(https://www2.math.ethz.ch/EMIS/journals/TAC/volumes/12/2/12-02.pdf#page=27).
-/

@[expose] public section

open CategoryTheory Limits Opposite PartialOrder SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- The chains whose subsets all lie in the indicated collection of vertices. -/
def subdivisionWithin (n : ℕ) (V : Set (Fin (n + 1))) :
    (SimplexCategory.sd.{u}.obj ⦋n⦌).Subcomplex where
  obj d := {c | ∀ k : Fin (d.unop.len + 1), ∀ v ∈ (c.obj k).finset, v.down ∈ V}
  map f _ hc := fun k v hv ↦ hc (f.unop.toOrderHom k) v hv

/-- In a nested chain it suffices to check the last subset. -/
theorem mem_subdivisionWithin_iff {n : ℕ} {V : Set (Fin (n + 1))} {d : SimplexCategoryᵒᵖ}
    (c : (SimplexCategory.sd.{u}.obj ⦋n⦌).obj d) :
    c ∈ (subdivisionWithin n V).obj d ↔
      ∀ v ∈ (c.obj (Fin.last d.unop.len)).finset, v.down ∈ V := by
  refine ⟨fun h ↦ h _, fun h k v hv ↦ h v ?_⟩
  exact (leOfHom (c.map (homOfLE (Fin.le_last k)))) hv

/-- The union of the subdivisions of the facets retained in a horn. -/
def subdivisionHorn (n : ℕ) (i : Fin (n + 1)) :
    (SimplexCategory.sd.{u}.obj ⦋n⦌).Subcomplex :=
  ⨆ j : {j : Fin (n + 1) // j ≠ i}, subdivisionWithin n (↑(({j.val} : Finset (Fin (n + 1)))ᶜ))

theorem mem_subdivisionHorn_iff {n : ℕ} {i : Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    (c : (SimplexCategory.sd.{u}.obj ⦋n⦌).obj d) :
    c ∈ (subdivisionHorn n i).obj d ↔
      ∃ j : Fin (n + 1), j ≠ i ∧ ULift.up j ∉ (c.obj (Fin.last d.unop.len)).finset := by
  simp only [subdivisionHorn, Subfunctor.iSup_obj, Set.mem_iUnion, mem_subdivisionWithin_iff]
  constructor
  · rintro ⟨⟨j, hj⟩, h⟩
    refine ⟨j, hj, fun hj' ↦ ?_⟩
    have hmem : j ∈ ({j} : Finset (Fin (n + 1)))ᶜ := h (ULift.up j) hj'
    exact (Finset.mem_compl.1 hmem) (Finset.mem_singleton_self j)
  · rintro ⟨j, hj, h⟩
    refine ⟨⟨j, hj⟩, fun v hv ↦ ?_⟩
    let w : ULift.{u} (Fin (n + 1)) := v
    change w.down ∈ ({j} : Finset (Fin (n + 1)))ᶜ
    refine Finset.mem_compl.2 fun e ↦ h ?_
    exact (ULift.ext (Finset.mem_singleton.1 e) : w = ULift.up j) ▸ hv

private theorem chainsMap_le_iff {α β : Type u} [LinearOrder α] [LinearOrder β]
    (g : α →o β) (hg : Function.Injective g) (a b : NonemptyFiniteChains α) :
    a.map g ≤ b.map g ↔ a ≤ b := by
  constructor
  · intro h x hx
    obtain ⟨y, hy, he⟩ := (NonemptyFiniteChains.mem_map_iff b g (g x)).1
      (h ((NonemptyFiniteChains.mem_map_iff a g (g x)).2 ⟨x, hx, rfl⟩))
    exact hg he ▸ hy
  · exact fun h ↦ (NonemptyFiniteChains.orderHomMap g).monotone h

private def chainsPreimage {α β : Type u} [LinearOrder α] [LinearOrder β]
    (g : α →o β) (hg : Function.Injective g) (b : NonemptyFiniteChains β)
    (hb : ∀ v ∈ b.finset, v ∈ Set.range g) : NonemptyFiniteChains α where
  finset := b.finset.preimage g hg.injOn
  nonempty := by
    obtain ⟨v, hv⟩ := b.nonempty
    obtain ⟨w, rfl⟩ := hb v hv
    exact ⟨w, Finset.mem_preimage.2 hv⟩
  comparable a b := le_total a.val b.val

private theorem chainsPreimage_map {α β : Type u} [LinearOrder α] [LinearOrder β]
    (g : α →o β) (hg : Function.Injective g) (b : NonemptyFiniteChains β)
    (hb : ∀ v ∈ b.finset, v ∈ Set.range g) :
    (chainsPreimage g hg b hb).map g = b := by
  ext v
  simp only [NonemptyFiniteChains.mem_map_iff, chainsPreimage, Finset.mem_preimage]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw
  · intro hv
    obtain ⟨w, rfl⟩ := hb v hv
    exact ⟨w, hv, rfl⟩

private theorem sd_map_obj {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌)
    {d : SimplexCategoryᵒᵖ} (c : (SimplexCategory.sd.{u}.obj ⦋a⦌).obj d)
    (k : Fin (d.unop.len + 1)) :
    (((SimplexCategory.sd.map f).app d) c).obj k =
      (c.obj k).map f.toOrderHom.uliftMap := rfl

private theorem injective_sd_map_app {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌)
    (hf : Function.Injective f.toOrderHom) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((SimplexCategory.sd.{u}.map f).app d) := by
  intro x y h
  apply nerve.ext_of_isThin
  funext k
  have hk := congrArg (fun z : (SimplexCategory.sd.{u}.obj ⦋b⦌).obj d ↦ z.obj k) h
  rw [sd_map_obj, sd_map_obj] at hk
  let g : ULift.{u} (Fin (a + 1)) →o ULift.{u} (Fin (b + 1)) := f.toOrderHom.uliftMap
  have hg : Function.Injective g := fun _ _ h ↦ ULift.ext (hf (congrArg ULift.down h))
  exact le_antisymm ((chainsMap_le_iff g hg _ _).1 hk.le)
    ((chainsMap_le_iff g hg _ _).1 hk.ge)

private theorem range_sd_map {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌)
    (hf : Function.Injective f.toOrderHom) :
    Subcomplex.range (SimplexCategory.sd.{u}.map f) =
      subdivisionWithin b (Set.range f.toOrderHom) := by
  ext d c
  constructor
  · rintro ⟨x, rfl⟩ k v hv
    rw [sd_map_obj] at hv
    obtain ⟨w, _, h⟩ := (NonemptyFiniteChains.mem_map_iff _ _ _).1 hv
    exact ⟨w.down, congrArg ULift.down h⟩
  · intro hc
    let g : ULift.{u} (Fin (a + 1)) →o ULift.{u} (Fin (b + 1)) := f.toOrderHom.uliftMap
    have hg : Function.Injective g := fun _ _ h ↦ ULift.ext (hf (congrArg ULift.down h))
    have hl (k : Fin (d.unop.len + 1)) (v) (hv : v ∈ (c.obj k).finset) :
        v ∈ Set.range g := by
      obtain ⟨w, hw⟩ := hc k v hv
      exact ⟨ULift.up w, ULift.ext hw⟩
    let z : Fin (d.unop.len + 1) →o NonemptyFiniteChains (ULift.{u} (Fin (a + 1))) :=
      { toFun := fun k ↦ chainsPreimage g hg (c.obj k) (hl k)
        monotone' := fun k l h ↦ by
          apply (chainsMap_le_iff g hg _ _).1
          change (chainsPreimage g hg (c.obj k) (hl k)).map g ≤
            (chainsPreimage g hg (c.obj l) (hl l)).map g
          exact (congrArg₂ (· ≤ ·) (chainsPreimage_map g hg (c.obj k) (hl k))
            (chainsPreimage_map g hg (c.obj l) (hl l))).mpr
            (leOfHom (c.map (homOfLE h))) }
    refine ⟨z.monotone.functor, ?_⟩
    apply nerve.ext_of_isThin
    funext k
    exact (sd_map_obj f z.monotone.functor k).trans (chainsPreimage_map g hg (c.obj k) (hl k))

private abbrev sdFaceMap {n : ℕ} (V : Finset (Fin (n + 1))) :
    SSet.sd.obj (stdSimplex.face.{u} V : SSet.{u}) ⟶ SimplexCategory.sd.obj ⦋n⦌ :=
  SSet.sd.map (stdSimplex.face V).ι ≫ (SSet.stdSimplex.sdIso.app ⦋n⦌).hom

private theorem sdFaceMap_properties {n : ℕ} (V : Finset (Fin (n + 1))) :
    Mono (sdFaceMap.{u} V) ∧
      Subcomplex.range (sdFaceMap.{u} V) = subdivisionWithin.{u} n (V : Set (Fin (n + 1))) := by
  classical
  generalize hV : V.card = m
  cases m with
  | zero =>
    have h0 : V = ∅ := Finset.card_eq_zero.1 hV
    subst V
    have hi : IsInitial (stdSimplex.face.{u} (∅ : Finset (Fin (n + 1))) : SSet.{u}) := by
      rw [stdSimplex.face_empty]
      exact Subcomplex.isInitialBot
    have hs := hi.isInitialObj SSet.sd
    have he (d : SimplexCategoryᵒᵖ) : IsEmpty
        ((SSet.sd.obj (stdSimplex.face.{u} (∅ : Finset (Fin (n + 1))))).obj d) := by
      let h := hs.isInitialObj ((evaluation _ _).obj d)
      exact Function.isEmpty (h.to PEmpty)
    refine ⟨(NatTrans.mono_iff_mono_app _).2 fun d ↦
      (CategoryTheory.mono_iff_injective _).2 fun x _ _ ↦ ((he d).false x).elim, ?_⟩
    ext d c
    constructor
    · rintro ⟨x, _⟩
      exact ((he d).false x).elim
    · intro hc
      obtain ⟨v, hv⟩ := (c.obj 0).nonempty
      have hmem := hc 0 v hv
      rw [Finset.coe_empty] at hmem
      exact hmem.elim
  | succ m =>
    let a : Fin (m + 1) ≃o V := monoEquivOfFin V (by simpa using hV)
    let f : ⦋m⦌ ⟶ ⦋n⦌ :=
      SimplexCategory.Hom.mk ((OrderHom.Subtype.val (· ∈ V)).comp a.toOrderEmbedding.toOrderHom)
    have hf : Function.Injective f.toOrderHom :=
      Subtype.val_injective.comp a.injective
    have hr : Set.range f.toOrderHom = (V : Set (Fin (n + 1))) := by
      ext v
      constructor
      · rintro ⟨x, rfl⟩
        exact (a x).property
      · intro hv
        exact ⟨a.symm ⟨v, hv⟩, congrArg Subtype.val (a.apply_symm_apply ⟨v, hv⟩)⟩
    let e₀ := stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy.{u} V m a)
    let e : SimplexCategory.sd.{u}.obj ⦋m⦌ ≅ SSet.sd.obj (stdSimplex.face V : SSet.{u}) :=
      (SSet.stdSimplex.sdIso.app ⦋m⦌).symm ≪≫ SSet.sd.mapIso e₀
    have he₀ : e₀.hom ≫ (stdSimplex.face V).ι = stdSimplex.map f := rfl
    have he : e.hom ≫ sdFaceMap V = SimplexCategory.sd.map f := by
      change ((SSet.stdSimplex.sdIso.app ⦋m⦌).inv ≫ SSet.sd.map e₀.hom) ≫
        (SSet.sd.map (stdSimplex.face V).ι ≫ (SSet.stdSimplex.sdIso.app ⦋n⦌).hom) = _
      have hnat := SSet.stdSimplex.sdIso.{u}.hom.naturality f
      simp only [Functor.comp_map] at hnat
      rw [Category.assoc, ← Category.assoc (SSet.sd.map e₀.hom), ← Functor.map_comp, he₀]
      exact (congrArg ((SSet.stdSimplex.sdIso.app ⦋m⦌).inv ≫ ·) hnat).trans
        (Iso.inv_hom_id_assoc _ _)
    have hm : Mono (SimplexCategory.sd.{u}.map f) :=
      (NatTrans.mono_iff_mono_app _).2 fun d ↦
        (CategoryTheory.mono_iff_injective _).2 (injective_sd_map_app f hf d)
    refine ⟨(mono_comp_iff_of_isIso e.hom _).1 (he.symm ▸ hm), ?_⟩
    have hs : Subcomplex.range (e.hom ≫ sdFaceMap V) = Subcomplex.range (sdFaceMap V) := by
      rw [Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]
    calc
      _ = Subcomplex.range (e.hom ≫ sdFaceMap V) := hs.symm
      _ = Subcomplex.range (SimplexCategory.sd.map f) := congrArg Subcomplex.range he
      _ = subdivisionWithin n (V : Set (Fin (n + 1))) := (range_sd_map f hf).trans
        (congrArg (subdivisionWithin n) hr)

private abbrev sdSubcomplexMap {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex) :
    SSet.sd.obj (A : SSet.{u}) ⟶ SimplexCategory.sd.obj ⦋n⦌ :=
  SSet.sd.map A.ι ≫ (SSet.stdSimplex.sdIso.app ⦋n⦌).hom

private theorem sdHomOfLE_comp {n : ℕ} {A B C : (Δ[n] : SSet.{u}).Subcomplex}
    (h : A ≤ B) (k : B ≤ C) :
    SSet.sd.map (Subcomplex.homOfLE h) ≫ SSet.sd.map (Subcomplex.homOfLE k) =
      SSet.sd.map (Subcomplex.homOfLE (h.trans k)) := by
  rw [← Functor.map_comp]
  rfl

private theorem sdHomOfLE_subcomplexMap {n : ℕ} {A B : (Δ[n] : SSet.{u}).Subcomplex}
    (h : A ≤ B) :
    SSet.sd.map (Subcomplex.homOfLE h) ≫ sdSubcomplexMap B = sdSubcomplexMap A := by
  rw [← Category.assoc, ← Functor.map_comp, Subcomplex.homOfLE_ι]

private theorem exists_sd_face_representative {n : ℕ} {J : Type}
    (V : J → Finset (Fin (n + 1))) {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : (⨆ j, stdSimplex.face (V j)) = A) {d : SimplexCategoryᵒᵖ}
    (x : (SSet.sd.obj (A : SSet.{u})).obj d) :
    ∃ j, ∃ y : (SSet.sd.obj (stdSimplex.face (V j) : SSet.{u})).obj d,
      ((SSet.sd.map (Subcomplex.homOfLE (le_iSup_of_le j le_rfl |>.trans hA.le))).app d) y = x := by
  let D : Subcomplex.MulticoequalizerDiagram A
      (fun j ↦ stdSimplex.face (V j)) (fun j k ↦ stdSimplex.face (V j ∩ V k)) :=
    ⟨hA, fun j k ↦ (stdSimplex.face_inter_face (V j) (V k)).symm⟩
  let hC := isColimitOfPreserves SSet.sd (Subcomplex.MulticoequalizerDiagram.isColimit D)
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj d) hC) x
  cases j with
  | right j => exact ⟨j, y, hy⟩
  | left pair =>
    obtain ⟨j, k⟩ := pair
    let hj : stdSimplex.face.{u} (V j ∩ V k) ≤ stdSimplex.face (V j) :=
      (stdSimplex.face_le_face_iff _ _).2 Finset.inter_subset_left
    let ha : stdSimplex.face.{u} (V j) ≤ A := (le_iSup _ j).trans hA.le
    refine ⟨j, ((SSet.sd.map (Subcomplex.homOfLE hj)).app d) y, ?_⟩
    change ((SSet.sd.map (Subcomplex.homOfLE (hj.trans ha))).app d) y = x at hy
    change ((SSet.sd.map (Subcomplex.homOfLE hj) ≫
      SSet.sd.map (Subcomplex.homOfLE ha)).app d) y = x
    exact (congrArg (fun f ↦ f.app d y) (sdHomOfLE_comp hj ha)).trans hy

private theorem mono_sdSubcomplexMap_of_faces {n : ℕ} {J : Type}
    (V : J → Finset (Fin (n + 1))) {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : (⨆ j, stdSimplex.face (V j)) = A) :
    Mono (sdSubcomplexMap A) := by
  classical
  refine (NatTrans.mono_iff_mono_app _).2 fun d ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  intro X Y h
  obtain ⟨j, x, rfl⟩ := exists_sd_face_representative V hA X
  obtain ⟨k, y, rfl⟩ := exists_sd_face_representative V hA Y
  let jA : stdSimplex.face.{u} (V j) ≤ A := (le_iSup _ j).trans hA.le
  let kA : stdSimplex.face.{u} (V k) ≤ A := (le_iSup _ k).trans hA.le
  change ((SSet.sd.map (Subcomplex.homOfLE jA) ≫ sdSubcomplexMap A).app d) x =
    ((SSet.sd.map (Subcomplex.homOfLE kA) ≫ sdSubcomplexMap A).app d) y at h
  rw [sdHomOfLE_subcomplexMap, sdHomOfLE_subcomplexMap] at h
  let c := (sdFaceMap (V j)).app d x
  have hj : c ∈ (subdivisionWithin n (V j : Set (Fin (n + 1)))).obj d :=
    (sdFaceMap_properties (V j)).2 ▸ ⟨x, rfl⟩
  have hk : c ∈ (subdivisionWithin n (V k : Set (Fin (n + 1)))).obj d :=
    (sdFaceMap_properties (V k)).2 ▸ ⟨y, h.symm⟩
  have hW : c ∈ (subdivisionWithin n (↑(V j ∩ V k) : Set (Fin (n + 1)))).obj d :=
    fun l v hv ↦ Finset.mem_inter.2 ⟨hj l v hv, hk l v hv⟩
  obtain ⟨z, hz⟩ := (sdFaceMap_properties (V j ∩ V k)).2.symm ▸ hW
  let hj' : stdSimplex.face.{u} (V j ∩ V k) ≤ stdSimplex.face (V j) :=
    (stdSimplex.face_le_face_iff _ _).2 Finset.inter_subset_left
  let hk' : stdSimplex.face.{u} (V j ∩ V k) ≤ stdSimplex.face (V k) :=
    (stdSimplex.face_le_face_iff _ _).2 Finset.inter_subset_right
  have injective_app (W : Finset (Fin (n + 1))) :
      Function.Injective ((sdFaceMap.{u} W).app d) :=
    (CategoryTheory.mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app _).1 (sdFaceMap_properties W).1 d)
  have hx : ((SSet.sd.map (Subcomplex.homOfLE hj')).app d) z = x := by
    apply injective_app (V j)
    change ((SSet.sd.map (Subcomplex.homOfLE hj') ≫ sdSubcomplexMap _).app d) z = c
    rw [sdHomOfLE_subcomplexMap]
    exact hz
  have hy : ((SSet.sd.map (Subcomplex.homOfLE hk')).app d) z = y := by
    apply injective_app (V k)
    change ((SSet.sd.map (Subcomplex.homOfLE hk') ≫ sdSubcomplexMap _).app d) z =
      (sdFaceMap (V k)).app d y
    rw [sdHomOfLE_subcomplexMap]
    exact hz.trans h
  change ((SSet.sd.map (Subcomplex.homOfLE jA)).app d) x =
    ((SSet.sd.map (Subcomplex.homOfLE kA)).app d) y
  rw [← hx, ← hy]
  change ((SSet.sd.map (Subcomplex.homOfLE hj') ≫
      SSet.sd.map (Subcomplex.homOfLE jA)).app d) z =
    ((SSet.sd.map (Subcomplex.homOfLE hk') ≫
      SSet.sd.map (Subcomplex.homOfLE kA)).app d) z
  rw [sdHomOfLE_comp, sdHomOfLE_comp]

private theorem range_sdSubcomplexMap_of_faces {n : ℕ} {J : Type}
    (V : J → Finset (Fin (n + 1))) {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : (⨆ j, stdSimplex.face (V j)) = A) :
    Subcomplex.range (sdSubcomplexMap A) =
      ⨆ j, subdivisionWithin n (V j : Set (Fin (n + 1))) := by
  ext d c
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨j, y, rfl⟩ := exists_sd_face_representative V hA x
    refine ⟨j, ?_⟩
    change (((SSet.sd.map (Subcomplex.homOfLE ((le_iSup (fun k ↦
      stdSimplex.face (V k)) j).trans hA.le)) ≫ sdSubcomplexMap A).app d) y) ∈ _
    rw [sdHomOfLE_subcomplexMap]
    exact (sdFaceMap_properties (V j)).2 ▸ ⟨y, rfl⟩
  · rintro ⟨j, hj⟩
    obtain ⟨y, hy⟩ := (sdFaceMap_properties (V j)).2.symm ▸ hj
    let h : stdSimplex.face.{u} (V j) ≤ A := (le_iSup _ j).trans hA.le
    refine ⟨((SSet.sd.map (Subcomplex.homOfLE h)).app d) y, ?_⟩
    change ((SSet.sd.map (Subcomplex.homOfLE h) ≫ sdSubcomplexMap A).app d) y = c
    rw [sdHomOfLE_subcomplexMap]
    exact hy

private def sdIsoOfFaces {n : ℕ} {J : Type}
    (V : J → Finset (Fin (n + 1))) {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : (⨆ j, stdSimplex.face (V j)) = A) :
    SSet.sd.obj (A : SSet.{u}) ≅
      ((⨆ j, subdivisionWithin n (V j : Set (Fin (n + 1)))) :
        (SimplexCategory.sd.{u}.obj ⦋n⦌).Subcomplex).toSSet :=
  letI := mono_sdSubcomplexMap_of_faces V hA
  asIso (Subcomplex.toRange (sdSubcomplexMap A)) ≪≫
    Subcomplex.toSSetFunctor.mapIso (eqToIso (range_sdSubcomplexMap_of_faces V hA))

set_option backward.isDefEq.respectTransparency false in
private theorem sdIsoOfFaces_hom_ι {n : ℕ} {J : Type}
    (V : J → Finset (Fin (n + 1))) {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : (⨆ j, stdSimplex.face (V j)) = A) :
    (sdIsoOfFaces V hA).hom ≫ (⨆ j, subdivisionWithin.{u} n
      (V j : Set (Fin (n + 1))) : (SimplexCategory.sd.obj ⦋n⦌).Subcomplex).ι =
      sdSubcomplexMap A := by
  have h {X : SSet.{u}} {B C : X.Subcomplex} (e : B = C) :
      Subcomplex.toSSetFunctor.map (eqToHom e) ≫ C.ι = B.ι := by
    subst C
    change (𝟙 (B : SSet.{u})) ≫ B.ι = B.ι
    exact Category.id_comp _
  change (Subcomplex.toRange (sdSubcomplexMap A) ≫ Subcomplex.toSSetFunctor.map
    (eqToHom (range_sdSubcomplexMap_of_faces V hA))) ≫ _ = _
  rw [Category.assoc, h, Subcomplex.toRange_ι]

/-- Subdivision identifies a horn with the union of the chains on its retained facets. -/
@[no_expose]
def sdHornIso (n : ℕ) (i : Fin (n + 1)) :
    SSet.sd.obj (SSet.horn.{u} n i : SSet.{u}) ≅ (subdivisionHorn.{u} n i).toSSet :=
  sdIsoOfFaces (fun j : {j : Fin (n + 1) // j ≠ i} ↦ {j.val}ᶜ)
    (SSet.horn_eq_iSup n i).symm

theorem sdHornIso_hom_ι (n : ℕ) (i : Fin (n + 1)) :
    (sdHornIso.{u} n i).hom ≫ (subdivisionHorn.{u} n i).ι =
      SSet.sd.map (SSet.horn.{u} n i).ι ≫ (SSet.stdSimplex.sdIso.app ⦋n⦌).hom :=
  sdIsoOfFaces_hom_ι (fun j : {j : Fin (n + 1) // j ≠ i} ↦ {j.val}ᶜ)
    (SSet.horn_eq_iSup n i).symm

/-- The chains of nonempty proper subsets in the subdivision of the standard simplex. -/
def subdivisionBoundary (n : ℕ) : (SimplexCategory.sd.{u}.obj ⦋n⦌).Subcomplex :=
  ⨆ j : Fin (n + 1), subdivisionWithin n (↑(({j} : Finset (Fin (n + 1)))ᶜ))

theorem mem_subdivisionBoundary_iff {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (c : (SimplexCategory.sd.{u}.obj ⦋n⦌).obj d) :
    c ∈ (subdivisionBoundary n).obj d ↔
      ∃ j : Fin (n + 1), ULift.up j ∉ (c.obj (Fin.last d.unop.len)).finset := by
  simp only [subdivisionBoundary, Subfunctor.iSup_obj, Set.mem_iUnion, mem_subdivisionWithin_iff]
  constructor
  · rintro ⟨j, h⟩
    refine ⟨j, fun hj ↦ ?_⟩
    have hmem : j ∈ ({j} : Finset (Fin (n + 1)))ᶜ := h (ULift.up j) hj
    exact (Finset.mem_compl.1 hmem) (Finset.mem_singleton_self j)
  · rintro ⟨j, h⟩
    refine ⟨j, fun v hv ↦ ?_⟩
    let w : ULift.{u} (Fin (n + 1)) := v
    change w.down ∈ ({j} : Finset (Fin (n + 1)))ᶜ
    refine Finset.mem_compl.2 fun e ↦ h ?_
    exact (ULift.ext (Finset.mem_singleton.1 e) : w = ULift.up j) ▸ hv

/-- Subdivision identifies the boundary with the chains of nonempty proper subsets. -/
@[no_expose]
def sdBoundaryIso (n : ℕ) :
    SSet.sd.obj (SSet.boundary.{u} n : SSet.{u}) ≅ (subdivisionBoundary.{u} n).toSSet :=
  sdIsoOfFaces (fun j : Fin (n + 1) ↦ {j}ᶜ) (SSet.boundary_eq_iSup n).symm

theorem sdBoundaryIso_hom_ι (n : ℕ) :
    (sdBoundaryIso.{u} n).hom ≫ (subdivisionBoundary.{u} n).ι =
      SSet.sd.map (SSet.boundary.{u} n).ι ≫ (SSet.stdSimplex.sdIso.app ⦋n⦌).hom :=
  sdIsoOfFaces_hom_ι (fun j : Fin (n + 1) ↦ {j}ᶜ) (SSet.boundary_eq_iSup n).symm

end

end LeanFormalizations.Quasicategories
