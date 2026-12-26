module

public import LeanFormalizations.InfinityCosmos.FiniteAdjunctionSpace
public import LeanFormalizations.InfinityCosmos.PrescribedImageFibration
import all LeanFormalizations.InfinityCosmos.FiniteAdjunctionSpace
import all LeanFormalizations.InfinityCosmos.JointTetrahedronSpaces
import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts

/-!
# Strict lifting over a moving pair of horns

At the finite stage of [A2 lifts §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md#3-higher-prescriptions-and-relative-images)
first lift the common parameter. Extend one horn, then prescribe its free
013 face on the boundary of the second tetrahedron. All three lifts must
agree strictly with the subfamily and its image. The bases need not be Kan.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra SSet MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.Quasicategories.JointTetrahedron.Relative

open PrescribedTriangle

noncomputable section

variable {Q R K L : SSet.{v}} {m : Q ⟶ R} {j : K ⟶ L}

private def Lifts (j : K ⟶ L) (m : Q ⟶ R) : Prop :=
  ∀ {A B : SSet.{v}} (i : A ⟶ B) [Mono i] (b : L ⟶ extensionCore A Q),
    HasLiftingProperty j (prescribedExtensionMap i m b)

private theorem extend (h : Lifts j m) {A B : SSet.{v}} (i : A ⟶ B) [Mono i]
    (a : K ⟶ extensionCore B Q) (b : L ⟶ extensionCore A Q) (w : L ⟶ extensionCore B R)
    (ha : a ≫ extensionCoreRestriction i Q = j ≫ b)
    (hw : w ≫ extensionCoreRestriction i R = b ≫ extensionCorePostcomp A m)
    (he : a ≫ extensionCorePostcomp B m = j ≫ w) :
    ∃ z : L ⟶ extensionCore B Q, j ≫ z = a ∧ z ≫ extensionCoreRestriction i Q = b ∧
      z ≫ extensionCorePostcomp B m = w := by
  have := h i b
  let p := prescribedExtensionMap i m b
  let t := pullback.lift a j ha
  let d := pullback.lift w (𝟙 L) (hw.trans (Category.id_comp _).symm)
  have sq : CommSq t j p d := by
    constructor
    dsimp only [t, d, p]
    apply pullback.hom_ext
    · rw [Category.assoc, prescribedExtensionMap_fst, pullback.lift_fst_assoc,
        Category.assoc, pullback.lift_fst, he]
    · rw [Category.assoc, prescribedExtensionMap_snd, pullback.lift_snd,
        Category.assoc, pullback.lift_snd, Category.comp_id]
  have hb := congrArg (· ≫ pullback.snd _ _) sq.fac_right
  have hx := congrArg (· ≫ pullback.fst _ _) sq.fac_right
  dsimp only [d, p] at hb hx
  rw [Category.assoc, prescribedExtensionMap_snd, pullback.lift_snd] at hb
  rw [Category.assoc, prescribedExtensionMap_fst, pullback.lift_fst] at hx
  refine ⟨sq.lift ≫ pullback.fst _ _, ?_, ?_, ?_⟩
  · dsimp only [t] at *
    rw [← Category.assoc, sq.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hb, Category.id_comp]
  · rw [Category.assoc, hx]

local notation "H" => Subcomplex.ι (horn 3 2)
local notation "δ" => stdSimplex.δ (2 : Fin 4)
local notation "d" => boundary.ι (2 : Fin 4)
local notation "r" => Subcomplex.ι (boundary 3)
local notation "res" => extensionCoreRestriction
local notation "post" => extensionCorePostcomp

private theorem boundary_square (Q : SSet.{v}) [Q.Quasicategory] :
    IsPullback (res d Q) (res inclusion Q) (res (boundary 2).ι Q) (res rimInHorn Q) :=
  (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
    (isPullback_pre_of_isPushout glue Q)
    (quasicategoryIsofibrations_pre_of_mono (boundary 2).ι Q)).flip

private theorem res_horn (Q : SSet.{v}) : res r Q ≫ res inclusion Q = res H Q := by
  rw [restrict_comp]; rfl

private theorem res_face (Q : SSet.{v}) : res r Q ≫ res d Q = res δ Q := by
  rw [restrict_comp]; rfl

variable [Q.Quasicategory] [R.Quasicategory]

private theorem last (h : Lifts j m)
    (a : K ⟶ extensionCore Δ[3] Q) (b : L ⟶ extensionCore Λ[3, 2] Q)
    (c : L ⟶ extensionCore Δ[2] Q) (w : L ⟶ extensionCore Δ[3] R)
    (hb : c ≫ res (boundary 2).ι Q = b ≫ res rimInHorn Q)
    (ha : a ≫ res H Q = j ≫ b) (hc : a ≫ res δ Q = j ≫ c)
    (hw : w ≫ res H R = b ≫ post _ m) (hd : w ≫ res δ R = c ≫ post _ m)
    (he : a ≫ post _ m = j ≫ w) :
    ∃ z : L ⟶ extensionCore Δ[3] Q, j ≫ z = a ∧ z ≫ res H Q = b ∧
      z ≫ res δ Q = c ∧ z ≫ post _ m = w := by
  let q := boundary_square Q
  let p := q.lift c b hb
  have hp₁ : p ≫ res d Q = c := q.lift_fst _ _ _
  have hp₂ : p ≫ res inclusion Q = b := q.lift_snd _ _ _
  have hp : a ≫ res r Q = j ≫ p := by
    apply q.hom_ext
    · rw [Category.assoc, res_face, hc, Category.assoc, hp₁]
    · rw [Category.assoc, res_horn, ha, Category.assoc, hp₂]
  have ht : w ≫ res r R = p ≫ post _ m := by
    apply (boundary_square R).hom_ext
    · rw [Category.assoc, res_face, hd, Category.assoc, ← extensionCoreRestriction_naturality,
        ← Category.assoc, hp₁]
    · rw [Category.assoc, res_horn, hw, Category.assoc, ← extensionCoreRestriction_naturality,
        ← Category.assoc, hp₂]
  obtain ⟨z, x, y, e⟩ := extend h r a p w hp ht he
  refine ⟨z, x, ?_, ?_, e⟩
  · rw [← res_horn, ← Category.assoc, y, hp₂]
  · rw [← res_face, ← Category.assoc, y, hp₁]

variable {T T' : SSet.{v}} {b : T ⟶ extensionCore ∂Δ[2] Q}
    {b' : T' ⟶ extensionCore ∂Δ[2] R} (s t : Horn b) (s' t' : Horn b')
    (k : T ⟶ T') (m : Q ⟶ R)
    (hs : s.hornMap ≫ post _ m = k ≫ s'.hornMap)
    (ht : t.hornMap ≫ post _ m = k ≫ t'.hornMap)

local notation "P" => left s t ≫ wholeMap s
local notation "U" => right s t ≫ wholeMap t
local notation "P'" => left s' t' ≫ wholeMap s'
local notation "U'" => right s' t' ≫ wholeMap t'
local notation "N" => Relative.compare s t s' t' k m hs ht

private theorem over (h : Lifts j m)
    (a : K ⟶ solutions s t) (w : L ⟶ solutions s' t') (x : L ⟶ T)
    (ha : j ≫ x = a ≫ base s t) (hw : x ≫ k = w ≫ base s' t')
    (e : a ≫ N = j ≫ w) :
    ∃ z : L ⟶ solutions s t, j ≫ z = a ∧ z ≫ N = w := by
  obtain ⟨a₁, a₂, ac⟩ := (solution_iff s t _ _ _).mp ⟨a, rfl, rfl, rfl⟩
  obtain ⟨w₁, w₂, wc⟩ := (solution_iff s' t' _ _ _).mp ⟨w, rfl, rfl, rfl⟩
  have e₁ : (a ≫ P) ≫ post _ m = j ≫ w ≫ P' := by
    rw [← Category.assoc j, ← e, Category.assoc a N, compare_left]
    simp only [Category.assoc]
  have e₂ : (a ≫ U) ≫ post _ m = j ≫ w ≫ U' := by
    rw [← Category.assoc j, ← e, Category.assoc a N, compare_right]
    simp only [Category.assoc]
  obtain ⟨u, ua, uh, uw⟩ := extend h H (a ≫ P) (x ≫ s.hornMap) (w ≫ P')
    (by rw [a₁, ← Category.assoc j, ha]) (by rw [w₁, Category.assoc x, hs,
      ← Category.assoc x, hw]) e₁
  have rim : (u ≫ res δ Q) ≫ res (boundary 2).ι Q = (x ≫ t.hornMap) ≫ res rimInHorn Q := by
    rw [Category.assoc, restrict_comp, ← rimInHorn_ι, ← restrict_comp, ← Category.assoc,
      uh, Category.assoc, s.onRim, Category.assoc, t.onRim]
  obtain ⟨v, va, vh, vc, vw⟩ := last h (a ≫ U) (x ≫ t.hornMap) _ (w ≫ U') rim
    (by rw [a₂, ← Category.assoc j, ha])
    (by rw [← Category.assoc j, ua, ac])
    (by rw [w₂, Category.assoc x, ht, ← Category.assoc x, hw])
    (by rw [Category.assoc u, extensionCoreRestriction_naturality, ← Category.assoc u, uw, wc]) e₂
  obtain ⟨z, zx, zu, zv⟩ := (solution_iff s t x u v).mpr ⟨uh, vh, vc.symm⟩
  refine ⟨z, Relative.ext s t ?_ ?_ ?_, Relative.ext s' t' ?_ ?_ ?_⟩
  · rw [Category.assoc, zx, ha]
  · rw [Category.assoc, zu, ua]
  · rw [Category.assoc, zv, va]
  · rw [Category.assoc, compare_base, ← Category.assoc, zx, hw]
  · rw [Category.assoc, compare_left, ← Category.assoc _ (wholeMap s),
      ← Category.assoc, zu, uw]
  · rw [Category.assoc, compare_right, ← Category.assoc _ (wholeMap t),
      ← Category.assoc, zv, vw]

private theorem lifting (hk : HasLiftingProperty j k) (h : Lifts j m) :
    HasLiftingProperty j N := by
  constructor
  intro a w sq
  have bq : CommSq (a ≫ base s t) j k (w ≫ base s' t') := by
    constructor
    rw [Category.assoc, ← compare_base s t s' t' k m hs ht, ← Category.assoc, sq.w,
      Category.assoc]
  obtain ⟨z, hz, hz'⟩ := over s t s' t' k m hs ht h a w bq.lift bq.fac_left bq.fac_right sq.w
  exact ⟨⟨z, hz, hz'⟩⟩

/-- Fibrations of base and receiving object give a Kan fibration on solutions. -/
theorem fibration_compare [Fibration k] (hm : quasicategoryIsofibrations m) :
    Fibration N := by
  apply (modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  apply lifting s t s' t' k m hs ht (((modelCategoryQuillen.fibration_iff _).1
    (inferInstance : Fibration k)) i hi)
  intro C D l hl y
  exact (modelCategoryQuillen.fibration_iff _).1
    (fibration_prescribedExtensionMap l m y hm) i hi

/-- Trivial fibrations give strict relative lifts for all monomorphisms. -/
theorem rlp_compare (hk : (monomorphisms SSet).rlp k)
    (hm : quasicategoryIsofibrations m) (he : categoricalEquivalences m) :
    (monomorphisms SSet).rlp N := by
  intro A B i hi
  apply lifting s t s' t' k m hs ht (hk i hi)
  intro C D l hl y
  exact rlp_prescribedExtensionMap l m y hm he i hi

end

end LeanFormalizations.Quasicategories.JointTetrahedron.Relative

open SimplicialCategory MonoidalCategory

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage

open HomotopyTwoCategory Quasicategories
open JointTetrahedron PrescribedTriangle HornFamilies JointTetrahedron.Relative

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)] (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

variable {D : Type w} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
    [Quasicategory (sHom (F.obj X) (F.obj Y))] [Quasicategory (sHom (F.obj Y) (F.obj X))]

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F
local notation "M" => leftMap f g η ε F ⊗ₘ rightMap f g η ε F
local notation "m" => F.map Y Y
local notation "o₁'" => omegaInput Ff Fg η' ε'
local notation "o₂'" => tauInput Ff Fg η' ε'

variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom (F.obj Y) (F.obj Y))]

/-- Both triangles and both tetrahedra vary in this fibration. -/
theorem fibration_image (h : quasicategoryIsofibrations (F.map X Y))
    (i : quasicategoryIsofibrations (F.map Y X)) (l : quasicategoryIsofibrations m) :
    Fibration (image f g η ε F) := by
  let := fibration_pairMap f g η ε F h i
  exact fibration_compare (omegaInput f g η ε) (tauInput f g η ε) o₁' o₂' (M) m
    (omega_post f g η ε F) (tau_post f g η ε F) l

/-- Simultaneously lift both triangles and both tetrahedra, including their
common face, with a prescribed image and a prescribed subfamily. -/
theorem rlp_image (h : quasicategoryIsofibrations (F.map X Y))
    (i : quasicategoryIsofibrations (F.map Y X)) (l : quasicategoryIsofibrations m)
    (e : categoricalEquivalences (F.map X Y)) (e' : categoricalEquivalences (F.map Y X))
    (e'' : categoricalEquivalences m) :
    (monomorphisms SSet).rlp (image f g η ε F) :=
  rlp_compare (omegaInput f g η ε) (tauInput f g η ε) o₁' o₂' (M) m
    (omega_post f g η ε F) (tau_post f g η ε F) (rlp_pairMap f g η ε F h i e e') l e''

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage
