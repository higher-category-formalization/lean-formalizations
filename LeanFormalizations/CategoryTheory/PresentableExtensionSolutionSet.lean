module

public import Mathlib.CategoryTheory.Presentable.Uniformization
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Presentable.Limits
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Small solution sets for countably many extension tests

A filtered-colimit-preserving functor pulls back a countable family of extension
tests between finitely presentable objects. Every map from a finitely presentable
object into an object passing the tests factors through one of a small family of
objects passing the tests. The proof bounds the set of tests at each stage of
a presentable diagram and iterates the common extension step along a sequence.
-/

public section

open CategoryTheory Limits Opposite

universe u v w s

namespace LeanFormalizations.CategoryTheory

variable {C : Type v} {E : Type w} [Category.{s} C] [Category.{u} E]
  (D : C ⥤ E) {A B : ℕ → E} (g : ∀ n, A n ⟶ B n)

private abbrev Tests (X : C) := ∀ n (a : A n ⟶ D.obj X), ∃ b, g n ≫ b = a

private theorem nat_cardinalLT {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 < κ) :
    HasCardinalLT ℕ κ := by
  have h : HasCardinalLT (ULift.{u} ℕ) κ := by
    simpa [hasCardinalLT_iff_cardinal_mk_lt] using hκ
  simpa only [hasCardinalLT_ulift_iff] using h

private theorem refineStage {κ : Cardinal.{u}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    {J : Type u} [SmallCategory J] [IsCardinalFiltered J κ] {F : J ⥤ C} {c : Cocone F}
    (hc : IsColimit (D.mapCocone c)) (hx : Tests D g c.pt)
    [∀ n, IsFinitelyPresentable.{u} (A n)] [∀ n, IsFinitelyPresentable.{u} (B n)]
    (hbound : ∀ j n, HasCardinalLT (A n ⟶ D.obj (F.obj j)) κ) (i : J) :
    ∃ (j : J) (m : i ⟶ j), ∀ n (a : A n ⟶ D.obj (F.obj i)),
      ∃ b : B n ⟶ D.obj (F.obj j), g n ≫ b = a ≫ D.map (F.map m) := by
  let K := Σ n : ℕ, A n ⟶ D.obj (F.obj i)
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  have step (a : K) : ∃ (j : J) (m : i ⟶ j) (b : B a.1 ⟶ D.obj (F.obj j)),
      g a.1 ≫ b = a.2 ≫ D.map (F.map m) := by
    obtain ⟨b, hb⟩ := hx a.1 (a.2 ≫ D.map (c.ι.app i))
    obtain ⟨j, b', h'⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc b
    have hEq : (a.2 ≫ (D.mapCocone c).ι.app i) =
        (g a.1 ≫ b') ≫ (D.mapCocone c).ι.app j :=
      hb.symm.trans ((congrArg (g a.1 ≫ ·) h').symm.trans (Category.assoc _ _ _).symm)
    let : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    have : IsCardinalPresentable (A a.1) κ :=
      isCardinalPresentable_monotone _ hκ.le _ (inferInstance : IsFinitelyPresentable.{u} (A a.1))
    obtain ⟨k, v, w, hvw⟩ := IsCardinalPresentable.exists_eq_of_isColimit κ hc a.2 (g a.1 ≫ b') hEq
    exact ⟨k, v, b' ≫ D.map (F.map w), (Category.assoc _ _ _).symm.trans hvw.symm⟩
  choose j m b hb using step
  have hK : HasCardinalLT K κ := hasCardinalLT_sigma _ κ (nat_cardinalLT hκ) (hbound i)
  obtain ⟨k, t, p, hp⟩ := IsCardinalFiltered.wideSpan m hK
  refine ⟨k, p, fun n a ↦ ⟨b ⟨n, a⟩ ≫ D.map (F.map (t ⟨n, a⟩)), ?_⟩⟩
  rw [← Category.assoc, hb ⟨n, a⟩, Category.assoc, ← D.map_comp, ← F.map_comp, hp ⟨n, a⟩]


private theorem factorTest {κ : Cardinal.{u}} [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ)
    [HasColimitsOfShape ℕ C] [LocallySmall.{u} C] [PreservesColimitsOfShape ℕ D]
    {J : Type u} [SmallCategory J] [IsCardinalFiltered J κ] [PreservesColimitsOfShape J D]
    {F : J ⥤ C} {c : Cocone F} (hc : IsColimit c) (hx : Tests D g c.pt)
    [∀ n, IsFinitelyPresentable.{u} (A n)] [∀ n, IsFinitelyPresentable.{u} (B n)]
    (hF : ∀ j, IsCardinalPresentable (F.obj j) κ)
    (hbound : ∀ j n, HasCardinalLT (A n ⟶ D.obj (F.obj j)) κ)
    {Z : C} [IsCardinalPresentable Z κ] (f : Z ⟶ c.pt) :
    ∃ Y, IsCardinalPresentable Y κ ∧ Tests D g Y ∧ ∃ (a : Z ⟶ Y) (b : Y ⟶ c.pt), a ≫ b = f := by
  classical
  obtain ⟨i, a, ha⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hc f
  have hstep := refineStage D g hκ (isColimitOfPreserves D hc) hx hbound
  choose next m hm using hstep
  let stage : ℕ → J := fun n ↦ Nat.rec i (fun _ j ↦ next j) n
  let T := Functor.ofSequence (fun n ↦ m (stage n))
  let V := T ⋙ F
  let Y := colimit V
  let b : Y ⟶ c.pt := colimit.desc V (c.whisker T)
  have hY : IsCardinalPresentable Y κ := by
    have (n : ℕ) : IsCardinalPresentable (V.obj n) κ := hF _
    apply isCardinalPresentable_of_isColimit _ (colimit.isColimit V) κ
    rw [hasCardinalLT_arrow_iff_of_isThin _ _ hκ.le]
    exact nat_cardinalLT hκ
  refine ⟨Y, hY, ?_, a ≫ colimit.ι V 0, b, ?_⟩
  · intro n s
    have h (k : ℕ) : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op (A k))) :=
      preservesSmallestFilteredColimits_of_preservesFilteredColimits _
    have (k : ℕ) : IsFinitelyPresentable.{0} (A k) :=
      isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr (h k)
    obtain ⟨k, s', hs⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
      (isColimitOfPreserves D (colimit.isColimit V)) s
    obtain ⟨b', hb'⟩ := hm (stage k) n s'
    refine ⟨b' ≫ D.map (colimit.ι V (k + 1)), ?_⟩
    change s' ≫ D.map (colimit.ι V k) = s at hs
    have hmap : V.map (homOfLE (Nat.le_add_right k 1)) = F.map (m (stage k)) := by
      change F.map (T.map _) = _
      rw [Functor.ofSequence_map_homOfLE_succ]
      rfl
    have heq : g n ≫ b' = s' ≫ D.map (V.map (homOfLE (Nat.le_add_right k 1))) :=
      hb'.trans (congrArg (fun m' ↦ s' ≫ D.map m') hmap).symm
    let b'' : B n ⟶ D.obj (V.obj (k + 1)) := b'
    change g n ≫ (b'' ≫ D.map (colimit.ι V (k + 1))) = s
    rw [← Category.assoc, show g n ≫ b'' = _ from heq, Category.assoc, ← D.map_comp, colimit.w, hs]
  · let a' : Z ⟶ V.obj 0 := a
    change (a' ≫ colimit.ι V 0) ≫ colimit.desc V (c.whisker T) = f
    rw [Category.assoc, colimit.ι_desc]
    exact ha


attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- A single small family of objects passing all extension tests suffices to
factor every map from a finitely presentable object to an object passing the
tests. The tests are in the codomain of a functor preserving filtered colimits. -/
theorem exists_smallFamily_of_extensionTests
    [IsAccessibleCategory.{u} C] [HasColimitsOfShape ℕ C]
    [PreservesFilteredColimitsOfSize.{u, u} D]
    [∀ n, IsFinitelyPresentable.{u} (A n)] [∀ n, IsFinitelyPresentable.{u} (B n)] :
    ∃ (ι : Type u) (Y : ι → C), (∀ i, ∀ n (a : A n ⟶ D.obj (Y i)), ∃ b, g n ≫ b = a) ∧
      ∀ {Z X : C} [IsFinitelyPresentable.{u} Z],
        (∀ n (a : A n ⟶ D.obj X), ∃ b, g n ≫ b = a) → ∀ f : Z ⟶ X,
        ∃ (i : ι) (a : Z ⟶ Y i) (b : Y i ⟶ X), a ≫ b = f := by
  let G (n : ℕ) := D ⋙ coyoneda.obj (op (A n))
  have hD (κ : Cardinal.{u}) [Fact κ.IsRegular] : D.IsCardinalAccessible κ :=
    ⟨fun J _ _ ↦ by
      have := isFiltered_of_isCardinalFiltered J κ
      infer_instance⟩
  have (n : ℕ) : Functor.IsAccessible.{u} (G n) := by
    have := hD Cardinal.aleph0
    exact Functor.isAccessible_of_isCardinalAccessible _ Cardinal.aleph0.{u}
  obtain ⟨κ₀, hκ₀, _, _, _, hG₀⟩ := IsCardinalAccessibleCategory.uniformization_of_small G
  obtain ⟨κ, _, hlt, _⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₀
  have hκ : Cardinal.aleph0 < κ := hκ₀.out.aleph0_le.trans_lt hlt.lt
  have : IsCardinalAccessibleCategory C κ := hlt.isCardinalAccessibleCategory C
  have hG (n : ℕ) : (G n).PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux (G n) hlt (fun X hX ↦
      isCardinalPresentable_monotone _ hlt.le _ ((hG₀ n).le_inverseImage_isCardinalPresentable X hX))
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator C κ
  let members : ObjectProperty C := isCardinalPresentable C κ ⊓ Tests D g
  have : ObjectProperty.IsClosedUnderIsomorphisms (Tests D g) :=
    ⟨fun e h n a ↦ by
      let i := D.mapIso e
      obtain ⟨b, hb⟩ := h n (a ≫ i.inv)
      exact ⟨b ≫ i.hom, by rw [← Category.assoc, hb, Category.assoc, i.inv_hom_id, Category.comp_id]⟩⟩
  have : ObjectProperty.EssentiallySmall.{u} members :=
    ObjectProperty.EssentiallySmall.of_le (inf_le_left : members ≤ isCardinalPresentable C κ)
  obtain ⟨ι, Y, hY⟩ := ObjectProperty.EssentiallySmall.exists_eq_isoClosure_ofObj.{u} members
  refine ⟨ι, Y, fun j ↦ (show members (Y j) from hY.ge _ (ObjectProperty.le_isoClosure _
    _ (ObjectProperty.ofObj_apply _ _))).2, ?_⟩
  intro Z X hZ hx f
  have : IsCardinalPresentable Z κ := isCardinalPresentable_monotone _ hκ.le _ hZ
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  have hF (j : J) : IsCardinalPresentable (p.diag.obj j) κ :=
    hP.le_isCardinalPresentable _ (p.prop_diag_obj j)
  have hBnd (j : J) (n : ℕ) : HasCardinalLT (A n ⟶ D.obj (p.diag.obj j)) κ := by
    have := hF j
    have := hG n
    exact (Types.isCardinalPresentable_iff κ).1
      (inferInstanceAs (IsCardinalPresentable ((G n).obj (p.diag.obj j)) κ))
  have : PreservesColimitsOfShape J D := by
    have := hD κ
    exact D.preservesColimitsOfShape_of_isCardinalAccessible κ J
  have : PreservesFilteredColimitsOfSize.{0, 0} D :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  obtain ⟨V, hV, hTest, a, b, hab⟩ := factorTest D g hκ p.isColimit hx hF hBnd f
  obtain ⟨_, ⟨i⟩, ⟨e⟩⟩ := hY.le _ (show members V from ⟨hV, hTest⟩)
  exact ⟨i, a ≫ e.hom, e.inv ≫ b, by simpa using hab⟩

end LeanFormalizations.CategoryTheory
