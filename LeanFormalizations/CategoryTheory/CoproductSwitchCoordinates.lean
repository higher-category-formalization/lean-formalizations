module

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.WellOrderContinuous

/-!
# A one-switch diagram indexed by cuts

For each individual map, read a cut as a functor to the walking arrow: the map is
crossed exactly when the cut moves past its label. At a limit cut, either the label has
not occurred, or its successor already lies strictly before the limit. In either case
the restricted diagram is constant up to isomorphism from an explicit earlier stage.
-/

@[expose] public section
open CategoryTheory Limits
namespace LeanFormalizations.CoproductSwitch
universe w z v u
variable {C : Type u} [Category.{v} C] {K : Type w} [LinearOrder K]

/-- The specified morphism, as a functor on the two-element ordered set. -/
def edge {X Y : C} (f : X ⟶ Y) : Bool ⥤ C where
  obj | false => X | true => Y
  map {a b} h := match a,b with
    | false,false => 𝟙 X
    | false,true => f
    | true,false => ((by decide : ¬ true ≤ false) (leOfHom h)).elim
    | true,true => 𝟙 Y
  map_id a := by cases a <;> rfl
  map_comp {a b c} g h := by
    cases a <;> cases b <;> cases c <;> first
      | exact ((by decide : ¬ true ≤ false) (leOfHom g)).elim
      | exact ((by decide : ¬ true ≤ false) (leOfHom h)).elim
      | exact (Category.id_comp _).symm
      | exact (Category.comp_id _).symm

/-- A label `i` has been switched at `k` exactly when `i < k`. -/
def cut (i : K) : K ⥤ Bool where
  obj k := decide (i < k)
  map {a b} g := homOfLE (by
    by_cases h : i < a
    · simp [h, h.trans_le (leOfHom g)]
    · simp [h])

variable {X Y : C} (f : X ⟶ Y) (i : K)

abbrev coordinate := cut i ⋙ edge f

/-- The original source maps into a stage and a stage maps to the original target. -/
def enter (k : K) : X ⟶ (coordinate f i).obj k := (edge f).map (homOfLE (Bool.false_le _))
def exitMap (k : K) : (coordinate f i).obj k ⟶ Y := (edge f).map (homOfLE (Bool.le_true _))

@[reassoc] theorem enter_map {a b : K} (g : a ⟶ b) :
    enter f i a ≫ (coordinate f i).map g = enter f i b :=
  ((edge f).map_comp (homOfLE (Bool.false_le _)) ((cut i).map g)).symm

@[reassoc] theorem map_exit {a b : K} (g : a ⟶ b) :
    (coordinate f i).map g ≫ exitMap f i b = exitMap f i a :=
  ((edge f).map_comp ((cut i).map g) (homOfLE (Bool.le_true _))).symm

@[reassoc] theorem enter_exit (a : K) : enter f i a ≫ exitMap f i a = f :=
  ((edge f).map_comp (homOfLE (Bool.false_le ((cut i).obj a))) (homOfLE (Bool.le_true _))).symm

private theorem isoBool {a b : Bool} (f : a ⟶ b) (h : a = b) : IsIso f := by
  subst b; rw [Subsingleton.elim f (𝟙 _)]; infer_instance

theorem enter_iso {a : K} (h : ¬ i < a) : IsIso (enter f i a) := by
  let _ := isoBool (homOfLE (Bool.false_le ((cut i).obj a))) (by simp [cut, h])
  exact (edge f).map_isIso _

theorem exit_iso {a : K} (h : i < a) : IsIso (exitMap f i a) := by
  let _ := isoBool (homOfLE (Bool.le_true ((cut i).obj a))) (by simp [cut, h])
  exact (edge f).map_isIso _

theorem stationary {a b : K} (g : a ⟶ b) (h : i < a ↔ i < b) : IsIso ((coordinate f i).map g) := by
  let _ := isoBool ((cut i).map g) (by simp [cut, h])
  exact (edge f).map_isIso _

/-- At any limit the evaluation at this fixed coordinate has stabilized before the cut. -/
theorem stabilizes [OrderBot K] [SuccOrder K] {m : K} (hm : Order.IsSuccLimit m) :
    ∃ a : Set.Iio m, ∀ (b : K), a.val ≤ b → b ≤ m → (i < a.val ↔ i < b) := by
  by_cases h : i < m
  · refine ⟨⟨Order.succ i, hm.succ_lt h⟩, fun b hab _ ↦ ?_⟩
    have hi := Order.lt_succ_of_not_isMax (not_isMax_of_lt h)
    exact iff_of_true hi (hi.trans_le hab)
  · refine ⟨⟨⊥,hm.bot_lt⟩, fun b _ hbm ↦ ?_⟩
    exact iff_of_false (not_lt_of_ge bot_le) (fun e ↦ h (e.trans_le hbm))

instance [OrderBot K] [SuccOrder K] : (coordinate f i).IsWellOrderContinuous where
  nonempty_isColimit m hm := by
    obtain ⟨a, ha⟩ := stabilizes i hm
    let c := (Set.principalSegIio m).cocone (coordinate f i)
    let _ : Nonempty (Set.Iio m) := ⟨a⟩
    have h : ((Set.principalSegIio m).monotone.functor ⋙ coordinate f i).IsEventuallyConstantFrom a :=
      fun {b} g ↦ stationary f i (homOfLE (show a.val ≤ b.val from leOfHom g))
        (ha b (leOfHom g) b.property.le)
    let _ : IsIso (c.ι.app a) := stationary f i (homOfLE a.property.le) (ha m a.property.le le_rfl)
    exact ⟨h.isColimitOfIsIso c⟩

end LeanFormalizations.CoproductSwitch
