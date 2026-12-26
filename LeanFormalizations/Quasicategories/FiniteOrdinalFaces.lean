module

public import LeanFormalizations.Quasicategories.SimplexCoordinatesRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.Data.Finset.Sort
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Order.Preorder.Finite
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Finite ordered nerves and their literal faces

Cisinski, Higher Categories and Homotopical Algebra, 1.4.5 (1.4.5.1–4).
The inclusion of a finite ordered subset is its actual nerve map. Under
the standard-simplex comparison its range is the corresponding face.
The boundary and horn are indexed by all proper subsets (containing the
distinguished vertex for the horn), and the spine uses adjacent pairs.
The finite ordinal nerves are rigid, as in the source footnote.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.FiniteOrdinalFaces

/-- The actual standard-simplex comparison for a supplied enumeration. -/
def ordinalNerveIso {E : Type u} [LinearOrder E] {n : ℕ}
    (e : E ≃o Fin (n + 1)) : (Δ[n] : SSet.{u}) ≅ nerve E :=
  stdSimplex.isoOfRepresentableBy (nerve.representableBy E e)

@[simp] theorem ordinalNerveIso_hom_app_obj {E : Type u} [LinearOrder E]
    {n d : ℕ} (e : E ≃o Fin (n + 1)) (x : (Δ[n] : SSet.{u}) _⦋d⦌)
    (i : Fin (d + 1)) :
    ((ordinalNerveIso e).hom.app _ x).obj i = e.symm (x i) := rfl

@[simp] theorem ordinalNerveIso_inv_app_apply {E : Type u} [LinearOrder E]
    {n d : ℕ} (e : E ≃o Fin (n + 1)) (x : (nerve E) _⦋d⦌)
    (i : Fin (d + 1)) :
    ((ordinalNerveIso e).inv.app _ x) i = e (x.obj i) := rfl

/-- Every finite nonempty linearly ordered nerve is a standard simplex. -/
theorem finiteOrdinalNerve_exists (E : Type u) [LinearOrder E] [Finite E] [Nonempty E] :
    ∃ n : ℕ, Nonempty ((Δ[n] : SSet.{u}) ≅ nerve E) := by
  classical
  let : Fintype E := Fintype.ofFinite E
  let n := Fintype.card E - 1
  have hp : 0 < Fintype.card E := Fintype.card_pos
  have hn : Fintype.card E = n + 1 := by
    dsimp [n]
    omega
  exact ⟨n, ⟨ordinalNerveIso (Fintype.orderIsoFinOfCardEq E hn).symm⟩⟩

/-- The nerve of the specified order embedding (in particular a subset inclusion). -/
abbrev ordinalInclusion {E F : Type u} [LinearOrder E] [LinearOrder F]
    (f : E ↪o F) : nerve E ⟶ nerve F :=
  nerveMap f.monotone.functor

@[simp] theorem ordinalInclusion_app_obj {E F : Type u} [LinearOrder E] [LinearOrder F]
    (f : E ↪o F) {d : SimplexCategoryᵒᵖ} (x : (nerve E).obj d)
    (i : Fin (d.unop.len + 1)) :
    ((ordinalInclusion f).app d x).obj i = f (x.obj i) := rfl

/-- The actual nerve inclusion is degreewise monic. -/
theorem ordinalInclusion_mono {E F : Type u} [LinearOrder E] [LinearOrder F]
    (f : E ↪o F) : Mono (ordinalInclusion f) := by
  refine (NatTrans.mono_iff_mono_app (ordinalInclusion f)).2 ?_
  intro d
  rw [CategoryTheory.mono_iff_injective]
  intro x y h
  apply nerve.ext_of_isThin
  funext i
  apply f.injective
  simpa only [ordinalInclusion_app_obj] using
    congrArg (fun z : (nerve F).obj d => z.obj i) h

/-- The lifted subtype inclusion, in the simplicial universe of the receiver. -/
def faceOrderEmbedding {n : ℕ} (S : Finset (Fin (n + 1))) :
    ULift.{u} (↥S) ↪o ULift.{u} (Fin (n + 1)) where
  toFun x := ⟨x.down.val⟩
  inj' := fun _ _ h => ULift.ext (Subtype.ext
    (congrArg (fun z : ULift.{u} (Fin (n + 1)) => z.down) h))
  map_rel_iff' := Iff.rfl

/-- The nerve of the literal subset, mapped into the standard simplex
by the inverse of its ordinary finite-ordinal comparison. -/
def faceNerveInclusion {n : ℕ} (S : Finset (Fin (n + 1))) :
    nerve (ULift.{u} (↥S)) ⟶ (Δ[n] : SSet.{u}) :=
  ordinalInclusion (faceOrderEmbedding.{u} S) ≫ (stdSimplex.isoNerve.{u} n).inv

@[simp] theorem faceNerveInclusion_app_apply {n d : ℕ}
    (S : Finset (Fin (n + 1))) (x : (nerve (ULift.{u} (↥S))) _⦋d⦌)
    (i : Fin (d + 1)) :
    ((faceNerveInclusion.{u} S).app _ x) i = (x.obj i).down.val := by
  change (((stdSimplex.isoNerve.{u} n).inv.app _)
      ((ordinalInclusion (faceOrderEmbedding.{u} S)).app _ x)) i = _
  simp only [stdSimplex.isoNerve_inv_app_apply, ordinalInclusion_app_obj]
  rfl

theorem faceNerveInclusion_mono {n : ℕ} (S : Finset (Fin (n + 1))) :
    Mono (faceNerveInclusion.{u} S) := by
  let : Mono (ordinalInclusion (faceOrderEmbedding.{u} S)) :=
    ordinalInclusion_mono (faceOrderEmbedding.{u} S)
  unfold faceNerveInclusion
  infer_instance

/-- The original geometric face is the actual range of the specified
nerve-subset inclusion, including the empty subset. -/
@[simp] theorem range_faceNerveInclusion {n : ℕ} (S : Finset (Fin (n + 1))) :
    Subcomplex.range (faceNerveInclusion.{u} S) = stdSimplex.face.{u} S := by
  ext m x
  rcases m with ⟨m⟩
  induction m using SimplexCategory.rec with
  | _ d =>
    rw [Subfunctor.range_obj, stdSimplex.mem_face_iff]
    constructor
    · rintro ⟨y, rfl⟩ i
      rw [faceNerveInclusion_app_apply]
      exact (y.obj i).down.property
    · intro hx
      let g : Fin (d + 1) → ULift.{u} (↥S) := fun i => ⟨⟨x i, hx i⟩⟩
      have hg : Monotone g := fun _ _ hij => stdSimplex.monotone_apply x hij
      let y : (nerve (ULift.{u} (↥S))) _⦋d⦌ := hg.functor
      refine ⟨y, ?_⟩
      apply stdSimplex.ext
      intro i
      simp only [faceNerveInclusion_app_apply]
      rfl

/-- The actual subset nerve identifies with the face itself. -/
noncomputable def faceNerveIso {n : ℕ} (S : Finset (Fin (n + 1))) :
    nerve (ULift.{u} (↥S)) ≅ (stdSimplex.face.{u} S : SSet.{u}) := by
  letI : Mono (faceNerveInclusion.{u} S) := faceNerveInclusion_mono S
  exact asIso (Subcomplex.toRange (faceNerveInclusion.{u} S)) ≪≫
    Subcomplex.eqToIso (range_faceNerveInclusion.{u} S)

/-- The identification is over the original ambient standard simplex. -/
@[simp] theorem faceNerveIso_hom_ι {n : ℕ} (S : Finset (Fin (n + 1))) :
    (faceNerveIso.{u} S).hom ≫ (stdSimplex.face.{u} S).ι = faceNerveInclusion.{u} S := by
  simp [faceNerveIso, Category.assoc, Subcomplex.eqToIso]

private theorem coSingletonProper {n : ℕ} (j : Fin (n + 1)) :
    ({j}ᶜ : Finset (Fin (n + 1))) ≠ Finset.univ := by
  intro h
  have hj : j ∈ ({j}ᶜ : Finset (Fin (n + 1))) := by rw [h]; simp
  simp at hj

private theorem subset_coSingleton {n : ℕ} (S : Finset (Fin (n + 1)))
    {j : Fin (n + 1)} (hj : j ∉ S) : S ≤ ({j}ᶜ : Finset (Fin (n + 1))) := by
  intro a ha
  rw [Finset.mem_compl, Finset.mem_singleton]
  rintro rfl
  exact hj ha

/-- The boundary is the union of the literal nerves of all proper subsets. -/
theorem boundary_eq_iSup_nerveFaces (n : ℕ) :
    boundary.{u} n =
      ⨆ S : {S : Finset (Fin (n + 1)) // S ≠ Finset.univ},
        Subcomplex.range (faceNerveInclusion.{u} S.1) := by
  classical
  simp only [range_faceNerveInclusion]
  rw [boundary_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    intro j
    exact le_iSup_of_le ⟨{j}ᶜ, coSingletonProper j⟩ le_rfl
  · apply iSup_le
    intro S
    have hS : ¬ ∀ j : Fin (n + 1), j ∈ S.1 :=
      fun h => S.property (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨j, hj⟩ := not_forall.mp hS
    exact le_iSup_of_le j ((stdSimplex.face_le_face_iff _ _).2 (subset_coSingleton S.1 hj))

/-- The positive-dimensional horn is the union of all proper subsets
containing the specified vertex, using their actual nerve inclusions. -/
theorem horn_eq_iSup_nerveFaces (n : ℕ) (i : Fin (n + 2)) :
    horn.{u} (n + 1) i =
      ⨆ S : {S : Finset (Fin (n + 2)) // S ≠ Finset.univ ∧ i ∈ S},
        Subcomplex.range (faceNerveInclusion.{u} S.1) := by
  classical
  simp only [range_faceNerveInclusion]
  rw [horn_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    intro j
    have hji : j.1 ≠ i := j.property
    have hi : i ∈ ({j.1}ᶜ : Finset (Fin (n + 2))) := by simpa using Ne.symm hji
    exact le_iSup_of_le ⟨{j.1}ᶜ, coSingletonProper j.1, hi⟩ le_rfl
  · apply iSup_le
    intro S
    have hS : ¬ ∀ j : Fin (n + 2), j ∈ S.1 :=
      fun h => S.property.1 (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨j, hj⟩ := not_forall.mp hS
    have hji : j ≠ i := by
      rintro rfl
      exact hj S.property.2
    exact le_iSup_of_le ⟨j, hji⟩
      ((stdSimplex.face_le_face_iff _ _).2 (subset_coSingleton S.1 hj))

/-- The positive-dimensional spine is the union of the actual nerves of
adjacent vertex pairs (the existing coordinate spine formula). -/
theorem spine_eq_iSup_nerveFaces (n : ℕ) :
    SimplexCoordinate.spineSubcomplex.{u} (n + 1) =
      ⨆ i : Fin (n + 1),
        Subcomplex.range (faceNerveInclusion.{u} {i.castSucc, i.succ}) := by
  simpa only [range_faceNerveInclusion] using SimplexCoordinate.spine_succ_eq.{u} n

/-- The standard simplex has no nonidentity automorphism. -/
theorem standardSimplex_automorphism_eq_refl (n : ℕ)
    (e : (Δ[n] : SSet.{u}) ≅ Δ[n]) : e = Iso.refl _ := by
  let a : ⦋n⦌ ≅ ⦋n⦌ := stdSimplex.fullyFaithful.preimageIso e
  have hinj : Function.Injective a.hom.toOrderHom :=
    SimplexCategory.mono_iff_injective.mp (inferInstance : Mono a.hom)
  have ha : a.hom.toOrderHom = OrderHom.id :=
    OrderHom.eq_id_of_injective _ hinj
  have ha' : a.hom = 𝟙 ⦋n⦌ := SimplexCategory.Hom.ext_iff.mpr ha
  apply Iso.ext
  calc
    e.hom = stdSimplex.{u}.map a.hom := (stdSimplex.fullyFaithful.map_preimage e.hom).symm
    _ = 𝟙 _ := by
      rw [ha']
      exact stdSimplex.{u}.map_id ⦋n⦌
    _ = (Iso.refl _).hom := rfl

/-- The finite nonempty ordered nerve is rigid (the source footnote). -/
theorem finiteOrdinalNerve_automorphism_eq_refl (E : Type u) [LinearOrder E]
    [Finite E] [Nonempty E] (e : nerve E ≅ nerve E) : e = Iso.refl _ := by
  obtain ⟨n, ⟨a⟩⟩ := finiteOrdinalNerve_exists E
  have h := standardSimplex_automorphism_eq_refl n (a ≪≫ e ≪≫ a.symm)
  have hh : a.hom ≫ e.hom ≫ a.inv = 𝟙 _ := by
    simpa [Category.assoc] using congrArg
      (fun b : (Δ[n] : SSet.{u}) ≅ Δ[n] => b.hom) h
  apply Iso.ext
  apply (cancel_epi a.hom).1
  apply (cancel_mono a.inv).1
  simpa [Category.assoc] using hh

end LeanFormalizations.Quasicategories.FiniteOrdinalFaces
