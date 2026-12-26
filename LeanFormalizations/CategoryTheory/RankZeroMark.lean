module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Ring.Int.Defs

/-!
# A zero mark between incomparable ranks

[HTT A.3.5.7–8, April 2017, p. 894](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912)
uses initial off-order Hom objects. For integer-module enrichment, an initial Hom
is a zero module: it still has a zero element. Here the two-object categories
are presented by their **original additive Homs**. The scalar profiles give the
walking arrow, the walking isomorphism, and two disjoint integer-scalar objects.
-/

@[expose] public section
open CategoryTheory

namespace LeanFormalizations.RankZeroMark

/-- A relation on two labels specifying which Hom groups carry unrestricted integers. -/
structure Profile where
  rel : Bool → Bool → Prop
  refl (a) : rel a a
  trans {a b c} : rel a b → rel b c → rel a c

/-- A fresh type of objects for each scalar profile. -/
def Obj (_ : Profile) : Type := Bool

instance (P : Profile) : DecidableEq (Obj P) := inferInstanceAs (DecidableEq Bool)

/-- If an entry is unsupported its only scalar is zero. -/
def coeff (P : Profile) (x y : Obj P) : AddSubgroup ℤ where
  carrier := {n | n = 0 ∨ P.rel x y}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro a b (rfl | h) hb
    · simpa only [zero_add] using hb
    · exact Or.inr h
  neg_mem' := by
    rintro a (rfl | h)
    · exact Or.inl neg_zero
    · exact Or.inr h

instance (P : Profile) : Category (Obj P) where
  Hom x y := coeff P x y
  id x := ⟨1, Or.inr (P.refl x)⟩
  comp {x y z} f g := ⟨f.val * g.val, by
    rcases f.property with h | h
    · exact Or.inl (by rw [h,zero_mul])
    rcases g.property with k | k
    · exact Or.inl (by rw [k,mul_zero])
    exact Or.inr (P.trans h k)⟩
  id_comp _ := Subtype.ext (one_mul _)
  comp_id _ := Subtype.ext (mul_one _)
  assoc _ _ _ := Subtype.ext (mul_assoc ..)

instance (P : Profile) : Preadditive (Obj P) where
  homGroup x y := inferInstanceAs (AddCommGroup (coeff P x y))
  add_comp _ _ _ _ _ _ := Subtype.ext (add_mul ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (mul_add ..)

/-- Two unrelated ranks, the ordered walking edge, and the mutually inverse edge. -/
abbrev separate : Profile := ⟨Eq, fun _ ↦ rfl, Eq.trans⟩
abbrev upper : Profile := ⟨(· ≤ ·), le_refl, le_trans⟩
abbrev connected : Profile := ⟨fun _ _ ↦ True, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

abbrev C := Obj separate
abbrev A := Obj upper
abbrev G := Obj connected
abbrev left (P : Profile) : Obj P := false
abbrev right (P : Profile) : Obj P := true

/-- The actual unit coefficient in the forward Hom. -/
def edge : left upper ⟶ right upper := ⟨1, Or.inr (by decide)⟩

/-- The generator inclusion in the strict walking isomorphism. -/
def invert : A ⥤ G where
  obj x := x
  map f := ⟨f.val, Or.inr trivial⟩

instance : invert.Additive where
  map_add := by intros; rfl

/-- Erase the forward off-diagonal scalar. -/
def cut {x y : A} (f : x ⟶ y) : (show C from x) ⟶ (show C from y) :=
  if h : x = y then ⟨f.val, Or.inr h⟩ else 0

private theorem cut_val {x y : A} (f : x ⟶ y) : (cut f).val = if x = y then f.val else 0 := by
  unfold cut; split <;> simp_all

private theorem scalar_comp {P : Profile} {x y z : Obj P} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).val = f.val * g.val := rfl

private theorem reverse_zero (f : right upper ⟶ left upper) : f.val = 0 :=
  f.property.resolve_right (by decide : ¬ (true ≤ false))

/-- The walking classifier carrying the forward generator to zero, not an omitted mark. -/
def zeroMark : A ⥤ C where
  obj x := x
  map f := cut f
  map_id x := by apply Subtype.ext; rw [cut_val, ite_eq_left rfl]; rfl
  map_comp {x y z} f g := by
    apply Subtype.ext
    change (cut (f ≫ g)).val = (cut f).val * (cut g).val
    rw [cut_val, scalar_comp, cut_val, cut_val]
    cases x <;> cases y <;> cases z <;> simp [reverse_zero] <;> intro h <;> exact (h rfl).elim

instance : zeroMark.Additive where
  map_add := by
    intro x y f g; apply Subtype.ext
    change (cut (f+g)).val = (cut f).val + (cut g).val
    rw [cut_val, cut_val, cut_val]; split
    · rfl
    · exact (zero_add _).symm

@[simp] theorem zeroMark_edge : zeroMark.map edge = 0 := by rfl

/-- The image under strict inversion has a specific two-sided inverse. -/
instance : IsIso (invert.map edge) := ⟨⟨⟨1,Or.inr trivial⟩,Subtype.ext (one_mul _),Subtype.ext (one_mul _)⟩⟩

/-- The nonzero identity in each pure block contrasts with the zero mixed Hom. -/
theorem id_ne_zero (x : C) : 𝟙 x ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg Subtype.val h)

theorem off_order {x y : C} (h : x ≠ y) (f : x ⟶ y) : f = 0 := by
  apply Subtype.ext
  exact f.property.resolve_right h

/-- In particular the two original endpoint objects are not isomorphic. -/
theorem not_iso : ¬ Nonempty (left separate ≅ right separate) := by
  rintro ⟨e⟩
  have h := e.hom_inv_id
  rw [off_order (Bool.false_ne_true : left separate ≠ right separate) e.hom, Limits.zero_comp] at h
  exact id_ne_zero _ h.symm

/-- The single mark occurs in neither lower chart of the discrete two-element rank poset. -/
theorem no_chart (a : Bool) : ¬ ((false : Bool) = a ∧ true = a) := by rintro ⟨h,k⟩; exact Bool.false_ne_true (h.trans k.symm)

end LeanFormalizations.RankZeroMark
