module

public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Actual gaps for functorial Kan cospan replacements

Factor both legs using the functorial horn factorization. This construction is strict on
maps of cospans, even before imposing any Kan or equivalence hypotheses. Compare the
original apex with this pullback, not just an abstract object of a homotopy category.
This is the Kan-space calculation in [HTT A.2.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=834).
-/

@[expose] public section
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen
universe u
namespace LeanFormalizations.Quasicategories.KanSquare
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual simplicial homotopy-inverse condition (also defined on non-Kan inputs). -/
abbrev HE : MorphismProperty SSet.{u} := fun _ _ f ↦ HasSimplicialHomotopyInverse f

/-- A strict inverse gives both simplicial homotopies without a Kan hypothesis. -/
theorem he_iso {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] : HE f := by
  refine ⟨inv f, ?_, ?_⟩
  · rw [IsIso.hom_inv_id]; exact ⟨simplicialHomotopyOfCylinder (CartesianMonoidalCategory.fst A Δ[1]) (by simp) (by simp)⟩
  · rw [IsIso.inv_hom_id]; exact ⟨simplicialHomotopyOfCylinder (CartesianMonoidalCategory.fst B Δ[1]) (by simp) (by simp)⟩

section Kan
variable {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex] [Z.KanComplex]

theorem cancel_left (f : X ⟶ Y) (g : Y ⟶ Z) (hf : HE f) : HE (f ≫ g) ↔ HE g := by
  let _ := (isIso_toKanHomotopyCategory_map_iff_of_kan f).2 hf
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm.trans <| by
    rw [Functor.map_comp, isIso_comp_left_iff, isIso_toKanHomotopyCategory_map_iff_of_kan]

theorem cancel_right (f : X ⟶ Y) (g : Y ⟶ Z) (hg : HE g) : HE (f ≫ g) ↔ HE f := by
  let _ := (isIso_toKanHomotopyCategory_map_iff_of_kan g).2 hg
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm.trans <| by
    rw [Functor.map_comp, isIso_comp_right_iff, isIso_toKanHomotopyCategory_map_iff_of_kan]

end Kan

/-- Mathlib's factorization structure with the exact one-leg hypotheses of the test. -/
abbrev Replacement {A S : SSet.{u}} (f : A ⟶ S) := HE.MapFactorizationData (fibrations SSet.{u}) f

abbrev horns := SSet.modelCategoryQuillen.J.{u}

/-- A single functorial choice is used for both slots of every cospan. -/
def hornData : horns.{u}.rlp.llp.FunctorialFactorizationData horns.{u}.rlp :=
  functorialFactorizationData _ _

variable {P A B S : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}

abbrev factor (f : A ⟶ S) := hornData.factorizationData f

instance (f : A ⟶ S) : Fibration (factor f).p := (SSet.modelCategoryQuillen.fibration_iff _).2 (factor f).hp
instance (f : A ⟶ S) [S.KanComplex] : (factor f).Z.KanComplex := isFibrant_of_fibration (factor f).p

/-- The entrance to the selected fibration is an actual homotopy equivalence on Kan inputs. -/
theorem factor_he (f : A ⟶ S) [A.KanComplex] [S.KanComplex] : HE (factor f).i := by
  obtain ⟨r,hr,H,h₀,h₁,_⟩ := exists_relativeDeformationRetraction_of_anodyne _ (factor f).hi
  exact hasSimplicialHomotopyInverse_of_strictRetraction _ r hr H h₀ h₁

/-- Use the functorial horn factorization as a one-leg replacement of a map between Kan complexes. -/
def chosen (f : A ⟶ S) [A.KanComplex] [S.KanComplex] : Replacement f :=
  ⟨_,(factor f).i,(factor f).p,(factor f).fac,factor_he f,(fibration_iff _).1 inferInstance⟩

/-- A Kan fibration is itself an admissible replacement. -/
def self (f : A ⟶ S) [Fibration f] : Replacement f :=
  ⟨A,𝟙 _,f,Category.id_comp _,he_iso _,(fibration_iff _).1 inferInstance⟩

/-- The one-leg comparison to the actual strict pullback of a caller's replacement. -/
def single (sq : CommSq fst snd f g) (r : Replacement f) : P ⟶ pullback r.p g :=
  pullback.lift (fst ≫ r.i) snd (by rw [Category.assoc, r.fac, sq.w])

/-- The raw existential test is meaningful for arbitrary simplicial sets. Its
replacement invariance will require Kan hypotheses. -/
structure IsHomotopyCartesian (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S) : Prop extends CommSq fst snd f g where
  exists_gap : ∃ r : Replacement f, HE (single toCommSq r)

/-- The two-sided model is strictly functorial on the original cospans. -/
abbrev resolved (f : A ⟶ S) (g : B ⟶ S) := pullback (factor f).p (factor g).p

instance (f : A ⟶ S) (g : B ⟶ S) [S.KanComplex] : (resolved f g).KanComplex := by
  let _ := kanFibration_pullback_snd (factor f).p (factor g).p
  exact isFibrant_of_fibration (pullback.snd (factor f).p (factor g).p)

/-- Canonical comparison of the original apex to the doubly resolved cospan. -/
def gap (sq : CommSq fst snd f g) : P ⟶ resolved f g :=
  pullback.lift (fst ≫ (factor f).i) (snd ≫ (factor g).i) (by simp only [Category.assoc, MapFactorizationData.fac, sq.w])

@[reassoc (attr := simp)] theorem gap_fst (sq : CommSq fst snd f g) :
    gap sq ≫ pullback.fst _ _ = fst ≫ (factor f).i := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem gap_snd (sq : CommSq fst snd f g) :
    gap sq ≫ pullback.snd _ _ = snd ≫ (factor g).i := pullback.lift_snd ..

variable {P' A' B' S' : SSet.{u}} {fst' : P' ⟶ A'} {snd' : P' ⟶ B'} {f' : A' ⟶ S'} {g' : B' ⟶ S'}

/-- Map of resolved cospans, with the same map on the base for both horn factorizations. -/
def map (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g') :
    resolved f g ⟶ resolved f' g' :=
  let α : Arrow.mk f ⟶ Arrow.mk f' := Arrow.homMk a z ha.symm
  let β : Arrow.mk g ⟶ Arrow.mk g' := Arrow.homMk b z hb.symm
  pullback.map _ _ _ _ (hornData.mapZ α) (hornData.mapZ β) z (hornData.mapZ_p α).symm (hornData.mapZ_p β).symm

@[reassoc] theorem map_fst (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g') :
    map a b z ha hb ≫ pullback.fst _ _ = pullback.fst _ _ ≫ hornData.mapZ (Arrow.homMk a z ha.symm) := by simp [map]
@[reassoc] theorem map_snd (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g') :
    map a b z ha hb ≫ pullback.snd _ _ = pullback.snd _ _ ≫ hornData.mapZ (Arrow.homMk b z hb.symm) := by simp [map]

theorem map_id (f : A ⟶ S) (g : B ⟶ S) : map (𝟙 A) (𝟙 B) (𝟙 S) (f' := f) (g' := g) (by simp) (by simp) = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [map_fst]
    exact (congrArg (pullback.fst (factor f).p (factor g).p ≫ ·) (hornData.mapZ_id f)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · rw [map_snd]
    exact (congrArg (pullback.snd (factor f).p (factor g).p ≫ ·) (hornData.mapZ_id g)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem map_comp {A'' B'' S'' : SSet.{u}} {f'' : A'' ⟶ S''} {g'' : B'' ⟶ S''}
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g')
    (a' : A' ⟶ A'') (b' : B' ⟶ B'') (z' : S' ⟶ S'') (ha' : f' ≫ z' = a' ≫ f'') (hb' : g' ≫ z' = b' ≫ g'') :
    map (a ≫ a') (b ≫ b') (z ≫ z') (by rw [← Category.assoc,ha,Category.assoc,ha',Category.assoc])
        (by rw [← Category.assoc,hb,Category.assoc,hb',Category.assoc]) = map a b z ha hb ≫ map a' b' z' ha' hb' := by
  apply pullback.hom_ext
  · simp only [Category.assoc, map_fst, map_fst_assoc]
    exact congrArg (pullback.fst _ _ ≫ ·)
      (hornData.mapZ_comp (Arrow.homMk a z ha.symm) (Arrow.homMk a' z' ha'.symm))
  · simp only [Category.assoc, map_snd, map_snd_assoc]
    exact congrArg (pullback.snd _ _ ≫ ·)
      (hornData.mapZ_comp (Arrow.homMk b z hb.symm) (Arrow.homMk b' z' hb'.symm))

/-- Naturality of the actual gap, including the original apex map. -/
theorem gap_map (sq : CommSq fst snd f g) (sq' : CommSq fst' snd' f' g')
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g')
    (u : P ⟶ P') (ua : fst ≫ a = u ≫ fst') (ub : snd ≫ b = u ≫ snd') :
    gap sq ≫ map a b z ha hb = u ≫ gap sq' := by
  apply pullback.hom_ext
  · simp only [Category.assoc,map_fst,gap_fst_assoc,gap_fst, hornData.i_mapZ, Arrow.homMk_left]
    rw [← Category.assoc, ua, Category.assoc]
  · simp only [Category.assoc,map_snd,gap_snd_assoc,gap_snd, hornData.i_mapZ, Arrow.homMk_left]
    rw [← Category.assoc, ub, Category.assoc]

end
end LeanFormalizations.Quasicategories.KanSquare
