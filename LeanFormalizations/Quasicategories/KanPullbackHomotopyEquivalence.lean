module

public import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.PullbackRelativeDeformation
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Base change of homotopy equivalences of Kan complexes

Factor the given homotopy equivalence by the ordinary horn small-object
argument. Between Kan complexes the first factor has a relative deformation,
and the second factor lifts all monomorphisms. Both properties can be
transported to the chosen pullback. This gives the Kan-complex base change
input to the gluing argument in Lurie, HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory

/-- A simplicial cylinder map with the prescribed endpoints defines a homotopy. -/
noncomputable def simplicialHomotopyOfCylinder {X Y : SSet.{u}} {f g : X ⟶ Y}
    (K : X ⊗ Δ[1] ⟶ Y) (h₀ : SSet.ι₀ ≫ K = f) (h₁ : SSet.ι₁ ≫ K = g) :
    SSet.Homotopy f g where
  h := K
  h₀ := h₀
  h₁ := h₁
  rel := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨x, _⟩
    exact x.property.elim

/-- A strict retraction with the specified cylinder homotopy gives a homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_of_strictRetraction {X Y : SSet.{u}}
    (i : X ⟶ Y) (r : Y ⟶ X) (hr : i ≫ r = 𝟙 X)
    (H : Y ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ H = r ≫ i) (h₁ : SSet.ι₁ ≫ H = 𝟙 Y) :
    HasSimplicialHomotopyInverse i :=
  ⟨r, ⟨simplicialHomotopyOfCylinder (fst X Δ[1]) (by simp [hr]) (by simp)⟩,
    ⟨simplicialHomotopyOfCylinder H h₀ h₁⟩⟩

/-- Lifting all monomorphisms gives a strict section with an ordinary
simplicial homotopy from its composite to the identity. -/
theorem hasSimplicialHomotopyInverse_of_rlp_monomorphisms {X Y : SSet.{u}}
    (p : X ⟶ Y) (hp : (monomorphisms SSet.{u}).rlp p) : HasSimplicialHomotopyInverse p := by
  let A : Y.Subcomplex := ⊥
  have sq : CommSq (Subcomplex.isInitialBot.to X) A.ι p (𝟙 Y) :=
    ⟨Subsingleton.elim _ _⟩
  have := hp A.ι (monomorphisms.infer_property A.ι)
  let s := sq.lift
  have hs : s ≫ p = 𝟙 Y := sq.fac_right
  obtain ⟨L, hL₀, hL₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hp
    (show (p ≫ s) ≫ p = p by rw [Category.assoc, hs, Category.comp_id])
    (show 𝟙 X ≫ p = p by simp)
  exact ⟨s, ⟨homotopyOfCoherentCylinder L hL₀ hL₁⟩,
    ⟨simplicialHomotopyOfCylinder (fst Y Δ[1]) (by simp [hs]) (by simp)⟩⟩

private theorem fibration_pullback_fst_of_fibration {X Y Z : SSet.{u}}
    (f : X ⟶ Z) (q : Y ⟶ Z) [Fibration q] : Fibration (pullback.fst f q) := by
  let J := SSet.modelCategoryQuillen.J.{u}
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  exact J.rlp.of_isPullback (IsPullback.of_hasPullback f q).flip
    ((SSet.modelCategoryQuillen.fibration_iff q).1 inferInstance)

/-- A simplicial homotopy equivalence of Kan complexes pulls back to a
simplicial homotopy equivalence along an ordinary Kan fibration. -/
theorem hasSimplicialHomotopyInverse_pullback_snd_of_fibration
    {X Y E : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) (q : E ⟶ Y) [Fibration q] (hf : HasSimplicialHomotopyInverse f) :
    HasSimplicialHomotopyInverse (pullback.snd f q) := by
  let J := SSet.modelCategoryQuillen.J.{u}
  let F := factorizationData J.rlp.llp J.rlp f
  let : Fibration F.p := (SSet.modelCategoryQuillen.fibration_iff _).2 F.hp
  let : F.Z.KanComplex := isFibrant_of_fibration F.p
  have hi : anodyneExtensions F.i := F.hi
  obtain ⟨r, hr, H, h₀, h₁, hside⟩ := exists_relativeDeformationRetraction_of_anodyne F.i hi
  have hiInv := hasSimplicialHomotopyInverse_of_strictRetraction F.i r hr H h₀ h₁
  let Xh : KanHomotopyCategory.{u} := ⟨X, inferInstance⟩
  let Yh : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  let Zh : KanHomotopyCategory.{u} := ⟨F.Z, inferInstance⟩
  let : IsIso (classOf (X := Xh) (Y := Zh) F.i) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hiInv
  have hfIso : IsIso (classOf (X := Xh) (Y := Yh) f) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hf
  let : IsIso (classOf (X := Xh) (Y := Zh) F.i ≫ classOf (Y := Yh) F.p) := by
    rw [← classOf_comp, F.fac]
    exact hfIso
  let : IsIso (classOf (X := Zh) (Y := Yh) F.p) :=
    IsIso.of_isIso_comp_left (classOf (X := Xh) F.i) _
  obtain ⟨s, ⟨K⟩, ⟨L⟩⟩ :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Zh) (Y := Yh) F.p).1 inferInstance
  have hp := rlp_monomorphisms_of_fibration_of_homotopyInverse F.p s K L
  let T := pullback F.p q
  let a : T ⟶ F.Z := pullback.fst F.p q
  let b : T ⟶ E := pullback.snd F.p q
  have hb : (monomorphisms SSet.{u}).rlp b :=
    (monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback F.p q) hp
  let : Fibration a := fibration_pullback_fst_of_fibration F.p q
  let : Mono F.i := mono_of_mono_fac hr
  obtain ⟨r', H', hr', _, h₀', h₁', _, _⟩ :=
    exists_pullback_relativeDeformationRetraction F.i a r hr H h₀ h₁ hside
  let R := pullback F.i a
  let j : R ⟶ T := pullback.snd F.i a
  have hj := hasSimplicialHomotopyInverse_of_strictRetraction j r' hr' H' h₀' h₁'
  let : Fibration (pullback.fst f q) := fibration_pullback_fst_of_fibration f q
  let : Fibration (pullback.fst F.i a) := fibration_pullback_fst_of_fibration F.i a
  let Eh : KanHomotopyCategory.{u} := ⟨E, isFibrant_of_fibration q⟩
  let Th : KanHomotopyCategory.{u} := ⟨T, isFibrant_of_fibration a⟩
  let Rh : KanHomotopyCategory.{u} := ⟨R, isFibrant_of_fibration (pullback.fst F.i a)⟩
  let Ph : KanHomotopyCategory.{u} := ⟨pullback f q, isFibrant_of_fibration (pullback.fst f q)⟩
  let e : pullback f q ≅ R :=
    (pullback.congrHom F.fac rfl).symm ≪≫ (pullbackRightPullbackFstIso F.p q F.i).symm
  have he : e.hom ≫ j ≫ b = pullback.snd f q := by
    rw [show e.hom = (pullback.congrHom F.fac rfl).inv ≫
      (pullbackRightPullbackFstIso F.p q F.i).inv from rfl,
      Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]
    rw [pullback.congrHom_inv]
    simp
  let : IsIso (classOf (X := Ph) (Y := Rh) e.hom) := by
    refine ⟨⟨classOf e.inv, ?_, ?_⟩⟩ <;> simp [← classOf_comp]
  let : IsIso (classOf (X := Rh) (Y := Th) j) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hj
  let : IsIso (classOf (X := Th) (Y := Eh) b) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 (hasSimplicialHomotopyInverse_of_rlp_monomorphisms b hb)
  apply (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Ph) (Y := Eh) _).1
  rw [← he, classOf_comp (Y := Rh), classOf_comp (Y := Th)]
  infer_instance

end LeanFormalizations.Quasicategories
