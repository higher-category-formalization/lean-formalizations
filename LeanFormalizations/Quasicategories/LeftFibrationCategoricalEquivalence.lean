module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct

/-!
# Categorical equivalences of left fibrations

A map over a common simplicial base between left fibrations is a categorical equivalence
if it induces homotopy equivalences on the strict vertex fibers. This is the left-fibration
comparison used on each second fiber in [HTT Proposition 2.4.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=159),
April 2017, printed pp. 140–141.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

local notation "toPoint" => SSet.stdSimplex.isTerminalObj₀.from

/-- The relative internal hom supplies a coherent homotopy from the composite of a
retraction over the base with the original left-anodyne map to the identity. -/
private theorem categoricalEquivalence_of_leftAnodyne_between_leftFibrations {A B S : SSet.{u}}
    {a : A ⟶ B} {p : B ⟶ S} (ha : leftAnodyneExtensions a)
    (hA : leftFibrations (a ≫ p)) (hB : leftFibrations p) :
    categoricalEquivalences a := by
  let square : CommSq (𝟙 A) a (a ≫ p) p := ⟨Category.id_comp _⟩
  obtain ⟨L⟩ := ((ha _ hA).sq_hasLift square).exists_lift
  let r := L.l
  have hRet : a ≫ r = 𝟙 A := L.fac_left
  have hBase : r ≫ (a ≫ p) = p := L.fac_right
  have hPre : a ≫ (r ≫ a) = a ≫ 𝟙 B := by
    rw [← Category.assoc, hRet, Category.id_comp, Category.comp_id]
  have hPost : (r ≫ a) ≫ p = 𝟙 B ≫ p := by
    rw [Category.assoc, hBase, Category.id_comp]
  let pb := Functor.PullbackObjObj.ofHasPullback internalHom a p
  have hPb := rlp_monomorphisms_internalHomComparison_of_leftAnodyne ha hB pb
  let point (f : B ⟶ B) : (Δ[0] : SSet.{u}) ⟶ (internalHom.obj (Opposite.op B)).obj B :=
    curry (fst B Δ[0] ≫ f)
  have point_pre (g : B ⟶ B) : point g ≫ (pre a).app B = curry (fst A Δ[0] ≫ a ≫ g) :=
    (curry_pre_app a (fst B Δ[0] ≫ g)).trans
      (congrArg (curry (A := A) (X := B)) (CartesianMonoidalCategory.whiskerRight_fst_assoc a Δ[0] g))
  have point_post (g : B ⟶ B) : point g ≫ (ihom B).map p = curry (fst B Δ[0] ≫ g ≫ p) :=
    (curry_natural_right (fst B Δ[0] ≫ g) p).symm.trans
      (congrArg (curry (A := B) (X := S)) (Category.assoc (fst B Δ[0]) g p))
  have hSame : point (r ≫ a) ≫ pb.π = point (𝟙 B) ≫ pb.π := by
    apply pb.hom_ext
    · rw [Category.assoc, Category.assoc, pb.π_fst]
      change point (r ≫ a) ≫ (pre a).app B = point (𝟙 B) ≫ (pre a).app B
      rw [point_pre, point_pre, hPre]
    · rw [Category.assoc, Category.assoc, pb.π_snd]
      change point (r ≫ a) ≫ (ihom B).map p = point (𝟙 B) ≫ (ihom B).map p
      rw [point_post, point_post, hPost]
  obtain ⟨K, h₀, h₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hPb hSame rfl
  let j : coherentIso.{u} ⟶ (Δ[0] : SSet.{u}) ⊗ coherentIso.{u} := lift (toPoint _) (𝟙 _)
  let G : coherentIso.{u} ⟶ (internalHom.obj (Opposite.op B)).obj B := j ≫ K
  let H : B ⊗ coherentIso.{u} ⟶ B := uncurry G
  have endpoint (v : coherentIso.{u} _⦋0⦌) (f : B ⟶ B)
      (hf : lift (𝟙 (Δ[0] : SSet.{u})) (SSet.const v) ≫ K = point f) :
      lift (𝟙 B) (SSet.const v) ≫ H = f := by
    let c : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} := SSet.const v
    have hj : c ≫ j = lift (𝟙 _) c := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [j]
    have hG : c ≫ G = point f :=
      (Category.assoc c j K).symm.trans ((congrArg (· ≫ K) hj).trans hf)
    have hc : (B ◁ c) ≫ H = fst B Δ[0] ≫ f :=
      (uncurry_natural_left c G).symm.trans
        ((congrArg (uncurry (A := B) (X := B)) hG).trans (uncurry_curry _))
    have he : lift (𝟙 B) (toPoint B) ≫ (B ◁ c) = lift (𝟙 B) (SSet.const v) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [c, SSet.comp_const]
    rw [← he, Category.assoc, hc, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  exact (categoricalEquivalences_of_coherentDeformationRetraction hRet H
    (endpoint coherentIso.x₀ _ h₀) (endpoint coherentIso.x₁ _ h₁)).2

/-- A comparison of left fibrations over any simplicial set is a categorical equivalence
if its actual strict vertex fiber maps are invertible in the Kan homotopy category. -/
theorem categoricalEquivalences_of_leftFibrations_of_vertexFibers {S : SSet.{u}} {X Y : Over S}
    (i : X ⟶ Y) (hx : leftFibrations X.hom) (hy : leftFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left)) :
    categoricalEquivalences i.left := by
  obtain ⟨M, a, p, fac, hM, ha, hp⟩ := factors_leftFibration_comparison i hx hy h
  have hSource : leftFibrations (a.left ≫ M.hom) := (Over.w a).symm ▸ hx
  rw [← congrArg (fun f : X ⟶ Y ↦ f.left) fac]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalence_of_leftAnodyne_between_leftFibrations ha hSource hM)
    (categoricalEquivalence_of_rlp_monomorphisms hp)

end LeanFormalizations.Quasicategories
