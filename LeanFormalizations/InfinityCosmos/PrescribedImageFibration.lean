module

public import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
public import LeanFormalizations.Quasicategories.EquivalenceCorePullbacks
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbackInvariance
import all LeanFormalizations.InfinityCosmos.PrescribedTriangleSpaces
import all LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Relative image fibrations for prescribed cells

For [A2 lifts §3, rule 1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md#3-higher-prescriptions-and-relative-images)
take the core of the Leibniz cotensor and pull back along the actual
family of boundaries and images. This applies to either of the triangles
of *Elements* Definition 2.1.1 with the unit and counit representatives fixed.
-/

public section

open CategoryTheory Limits MonoidalClosed HomotopicalAlgebra SimplicialCategory
open SSet MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {A B Q R T : SSet.{v}} (i : A ⟶ B) [Mono i]
    (m : Q ⟶ R) [Q.Quasicategory] [R.Quasicategory]

private theorem induced_pullback (b : T ⟶ extensionCore A Q)
    (P : internalHom.PullbackObjObj i m) :
    ∃ k : prescribedExtensions i (b ≫ extensionCorePostcomp A m) ⟶ equivalenceCore P.pt,
      IsPullback (pullback.fst (extensionCoreRestriction i Q) b)
        (prescribedExtensionMap i m b) (equivalenceCoreMap P.π) k := by
  let : ((internalHom.obj (op A)).obj Q).Quasicategory :=
    inferInstanceAs ((ihom A).obj Q).Quasicategory
  let : ((internalHom.obj (op A)).obj R).Quasicategory :=
    inferInstanceAs ((ihom A).obj R).Quasicategory
  have sq : IsPullback (equivalenceCoreMap P.snd) (equivalenceCoreMap P.fst)
      (extensionCoreRestriction i R) (extensionCorePostcomp A m) :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations P.isPullback
      (quasicategoryIsofibrations_pre_of_mono i R)).flip
  have p : equivalenceCoreMap P.π ≫ equivalenceCoreMap P.fst =
      extensionCoreRestriction i Q := by
    change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ = _
    rw [← Functor.map_comp, P.π_fst]
    rfl
  have q : equivalenceCoreMap P.π ≫ equivalenceCoreMap P.snd =
      extensionCorePostcomp B m := by
    change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ = _
    rw [← Functor.map_comp, P.π_snd]
    rfl
  have bot := IsPullback.of_right'
    (IsPullback.of_hasPullback (extensionCoreRestriction i R) (b ≫ extensionCorePostcomp A m)) sq
  have whole : IsPullback (pullback.fst (extensionCoreRestriction i Q) b)
      (prescribedExtensionMap i m b ≫ pullback.snd _ _)
      (equivalenceCoreMap P.π ≫ equivalenceCoreMap P.fst) b := by
    erw [prescribedExtensionMap_snd, p]
    exact IsPullback.of_hasPullback _ _
  refine ⟨_, whole.of_bot (v₁₂ := equivalenceCoreMap P.π) (v₁₁ := prescribedExtensionMap i m b)
    ?_ bot⟩
  apply sq.hom_ext
  · erw [Category.assoc, Category.assoc, q, sq.lift_fst, prescribedExtensionMap_fst]
    rfl
  · erw [Category.assoc, Category.assoc, p, sq.lift_snd, ← Category.assoc,
      prescribedExtensionMap_snd, pullback.condition]
    rfl

/-- The comparison with prescribed image is a Kan fibration even when
the base of the moving boundary is not Kan. -/
theorem fibration_prescribedExtensionMap (b : T ⟶ extensionCore A Q)
    (hm : quasicategoryIsofibrations m) : Fibration (prescribedExtensionMap i m b) := by
  let P := Functor.PullbackObjObj.ofHasPullback internalHom i m
  let : ((internalHom.obj (op A)).obj Q).Quasicategory :=
    inferInstanceAs ((ihom A).obj Q).Quasicategory
  let : P.pt.Quasicategory := (quasicategory_and_isofibration_of_isPullback P.isPullback.flip
    (quasicategoryIsofibrations_pre_of_mono i R)).1
  obtain ⟨_, s⟩ := induced_pullback i m b P
  exact (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback s
    ((modelCategoryQuillen.fibration_iff _).1
      (fibration_equivalenceCoreMap_of_quasicategoryIsofibrations _
        (quasicategoryIsofibrations_leibnizCotensor hm P))))


/-- A categorical equivalence of targets gives a categorical equivalence
of the Leibniz cotensor by any monomorphism. -/
theorem categoricalEquivalence_leibniz_of_target (P : internalHom.PullbackObjObj i m)
    (he : categoricalEquivalences m) : categoricalEquivalences P.π := by
  have sq : IsPullback P.fst P.snd ((ihom A).map m) ((pre i).app R) := P.isPullback
  have hf := quasicategoryIsofibrations_pre_of_mono i R
  have hs : categoricalEquivalences P.snd :=
    InfinityCosmos.categoricalEquivalences_of_pullbackMap
      (r := (ihom A).map m) (p := 𝟙 _) (q := 𝟙 _) sq (IsPullback.id_vert ((pre i).app R))
      hf hf rfl ((Category.comp_id _).trans (Category.id_comp _).symm) (he.ihom_map A) (categoricalEquivalences.id_mem _)
        (categoricalEquivalences.id_mem _) sq.w.symm rfl
  apply categoricalEquivalences.of_postcomp _ P.snd hs
  rw [P.π_snd]
  exact he.ihom_map B

/-- With a local equivalence in addition, strict lifts exist relative to
every parameter inclusion. There is no Kan assumption on T. -/
theorem rlp_prescribedExtensionMap (b : T ⟶ extensionCore A Q)
    (hm : quasicategoryIsofibrations m) (he : categoricalEquivalences m) :
    (monomorphisms SSet).rlp (prescribedExtensionMap i m b) := by
  let P := Functor.PullbackObjObj.ofHasPullback internalHom i m
  let : ((internalHom.obj (op A)).obj Q).Quasicategory :=
    inferInstanceAs ((ihom A).obj Q).Quasicategory
  let : P.pt.Quasicategory := (quasicategory_and_isofibration_of_isPullback P.isPullback.flip
    (quasicategoryIsofibrations_pre_of_mono i R)).1
  obtain ⟨_, s⟩ := induced_pullback i m b P
  exact (monomorphisms SSet).rlp.of_isPullback s
    (rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
      (quasicategoryIsofibrations_leibnizCotensor hm P) (categoricalEquivalence_leibniz_of_target i m P he))

private theorem fibration_changeTarget
    (b : Δ[0] ⟶ extensionCore A Q) (b' : Δ[0] ⟶ extensionCore A R)
    (h : b ≫ extensionCorePostcomp A m = b') (hm : quasicategoryIsofibrations m) :
    Fibration (PrescribedTriangle.changeTarget m i b b' h) := by
  subst b'
  exact fibration_prescribedExtensionMap i m b hm

private theorem rlp_changeTarget
    (b : Δ[0] ⟶ extensionCore A Q) (b' : Δ[0] ⟶ extensionCore A R)
    (h : b ≫ extensionCorePostcomp A m = b') (hm : quasicategoryIsofibrations m)
    (he : categoricalEquivalences m) :
    (monomorphisms SSet).rlp (PrescribedTriangle.changeTarget m i b b' h) := by
  subst b'
  exact rlp_prescribedExtensionMap i m b hm he

end

end LeanFormalizations.Quasicategories

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open HomotopyTwoCategory Quasicategories PrescribedTriangle

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))


variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)

section

variable [Quasicategory (sHom X Y)] [Quasicategory (sHom (F.obj X) (F.obj Y))]

theorem fibration_leftMap (h : quasicategoryIsofibrations (F.map X Y)) :
    Fibration (leftMap f g η ε F) := by
  unfold leftMap PrescribedTriangle.map
  exact fibration_changeTarget _ _ _ _ _ h

theorem rlp_leftMap (h : quasicategoryIsofibrations (F.map X Y))
    (e : categoricalEquivalences (F.map X Y)) :
    (monomorphisms SSet).rlp (leftMap f g η ε F) := by
  unfold leftMap PrescribedTriangle.map
  exact rlp_changeTarget _ _ _ _ _ h e

end

section

variable [Quasicategory (sHom Y X)] [Quasicategory (sHom (F.obj Y) (F.obj X))]

theorem fibration_rightMap (h : quasicategoryIsofibrations (F.map Y X)) :
    Fibration (rightMap f g η ε F) := by
  unfold rightMap PrescribedTriangle.map
  exact fibration_changeTarget _ _ _ _ _ h

theorem rlp_rightMap (h : quasicategoryIsofibrations (F.map Y X))
    (e : categoricalEquivalences (F.map Y X)) :
    (monomorphisms SSet).rlp (rightMap f g η ε F) := by
  unfold rightMap PrescribedTriangle.map
  exact rlp_changeTarget _ _ _ _ _ h e

end

open MonoidalCategory CartesianMonoidalCategory

private theorem pair_rlp {U U' W W' : SSet.{v}} {a : U ⟶ U'} {b : W ⟶ W'}
    {P : MorphismProperty SSet.{v}} (ha : P.rlp a) (hb : P.rlp b) :
    P.rlp (a ⊗ₘ b) := by
  intro K L j hj
  have := ha j hj
  have := hb j hj
  constructor
  intro x y sq
  have l : CommSq (x ≫ fst _ _) j a (y ≫ fst _ _) := by
    constructor
    rw [Category.assoc, ← tensorHom_fst, ← Category.assoc, sq.w, Category.assoc]
  have r : CommSq (x ≫ snd _ _) j b (y ≫ snd _ _) := by
    constructor
    rw [Category.assoc, ← tensorHom_snd, ← Category.assoc, sq.w, Category.assoc]
  refine ⟨⟨lift l.lift r.lift, ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, l.fac_left]
    · rw [Category.assoc, lift_snd, r.fac_left]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, l.fac_right]
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, r.fac_right]

variable [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (F.obj X) (F.obj Y))] [Quasicategory (sHom (F.obj Y) (F.obj X))]

/-- The two triangles vary independently over the fixed edges. -/
theorem fibration_pairMap (h : quasicategoryIsofibrations (F.map X Y))
    (k : quasicategoryIsofibrations (F.map Y X)) :
    Fibration (leftMap f g η ε F ⊗ₘ rightMap f g η ε F) :=
  (modelCategoryQuillen.fibration_iff _).2 (pair_rlp
    ((modelCategoryQuillen.fibration_iff _).1 (fibration_leftMap f g η ε F h))
    ((modelCategoryQuillen.fibration_iff _).1 (fibration_rightMap f g η ε F k)))

theorem rlp_pairMap (h : quasicategoryIsofibrations (F.map X Y))
    (k : quasicategoryIsofibrations (F.map Y X))
    (e : categoricalEquivalences (F.map X Y)) (e' : categoricalEquivalences (F.map Y X)) :
    (monomorphisms SSet).rlp (leftMap f g η ε F ⊗ₘ rightMap f g η ε F) :=
  pair_rlp (rlp_leftMap f g η ε F h e) (rlp_rightMap f g η ε F k e')

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
