module

public import Mathlib.CategoryTheory.Join.Basic
public import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Adjoining a terminal object as a join with a point

The ordinary slice property at the start of HTT §1.2.9 uses functors on
`J ⋆ [0]` whose restriction to `[0]` is fixed. For a thin category `D` with
a single object, the comparison with `WithTerminal J` has strict inverses.
Thus precomposition gives a bijection on the actual sets of functors with
prescribed vertex, even when the target has nontrivial isomorphisms.
-/

@[expose] public section

open CategoryTheory
open scoped CategoryTheory.Join

universe u v w t i h a b

namespace LeanFormalizations.Quasicategories.JoinWithTerminal

variable (J : Type u) [Category.{v} J] (D : Type w) [Category.{t} D]

/-- Collapse the entire right block to the new terminal object. -/
def collapse : J ⋆ D ⥤ WithTerminal J :=
  Join.mkFunctor WithTerminal.incl ((Functor.const D).obj WithTerminal.star)
    { app := fun p => WithTerminal.homFrom p.1
      naturality := by intros; exact Subsingleton.elim (α := PUnit) _ _ }

theorem inclLeft_collapse : Join.inclLeft J D ⋙ collapse J D = WithTerminal.incl := rfl

theorem inclRight_collapse :
    Join.inclRight J D ⋙ collapse J D = (Functor.const D).obj WithTerminal.star := rfl

theorem collapse_map_edge (j : J) (d : D) :
    (collapse J D).map (Join.edge j d) = WithTerminal.homFrom j := rfl

variable {D} (d : D)

/-- Realize the new vertex at a chosen object of the right block. -/
def insert : WithTerminal J ⥤ J ⋆ D :=
  WithTerminal.lift (Z := Join.right d) (Join.inclLeft J D) (fun j => Join.edge j d)
    (by intros; exact Subsingleton.elim (α := PUnit) _ _)

theorem incl_insert : WithTerminal.incl ⋙ insert J d = Join.inclLeft J D := rfl

theorem insert_obj_star : (insert J d).obj WithTerminal.star = Join.right d := rfl

theorem insert_map_homFrom (j : J) :
    (insert J d).map (WithTerminal.homFrom j) = Join.edge j d := rfl

theorem insert_collapse : insert J d ⋙ collapse J D = 𝟭 (WithTerminal J) := by
  refine Functor.ext (by rintro (_ | _) <;> rfl) ?_
  rintro (x | _) (y | _) f
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · exact Subsingleton.elim (α := PUnit) _ _
  · exact (WithTerminal.false_of_from_star f).elim
  · exact Subsingleton.elim (α := PUnit) _ _

theorem collapse_insert [Subsingleton D] [Quiver.IsThin D] :
    collapse J D ⋙ insert J d = 𝟭 (J ⋆ D) := by
  refine Functor.ext (fun x => match x with
    | .left _ => rfl
    | .right y => congrArg Join.right (Subsingleton.elim d y)) ?_
  intro x y f
  cases f using Join.homInduction with
  | left x y f =>
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  | right x y f =>
    exact ULift.ext (Subsingleton.elim _ _)
  | edge x y => exact Subsingleton.elim (α := PUnit) _ _

variable {J} {I : Type i} [Category.{h} I]

theorem collapse_naturality (D : Type w) [Category.{t} D] (f : I ⥤ J) :
    Join.mapPair f (𝟭 D) ⋙ collapse J D = collapse I D ⋙ WithTerminal.map f := by
  refine Functor.ext (by rintro (_ | _) <;> rfl) ?_
  intro x y g
  cases g using Join.homInduction with
  | left x y g =>
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  | right | edge => exact Subsingleton.elim (α := PUnit) _ _

theorem insert_naturality (f : I ⥤ J) :
    WithTerminal.map f ⋙ insert J d = insert I d ⋙ Join.mapPair f (𝟭 D) := by
  refine Functor.ext (by rintro (_ | _) <;> rfl) ?_
  rintro (x | _) (y | _) g
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  · exact Subsingleton.elim (α := PUnit) _ _
  · exact (WithTerminal.false_of_from_star g).elim
  · erw [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

variable (J) {C : Type a} [Category.{b} C] (X : C)

/-- A diagram on the join with its right restriction fixed as a functor. -/
abbrev FixedRight (D : Type w) [Category.{t} D] :=
  { F : J ⋆ D ⥤ C // Join.inclRight J D ⋙ F = (Functor.const D).obj X }

/-- A diagram with prescribed value at the freely adjoined vertex. -/
abbrev FixedStar :=
  { F : WithTerminal J ⥤ C // F.obj WithTerminal.star = X }

/-- The strict comparison on diagrams with a prescribed vertex. -/
def fixedEquiv (d : D) (X : C) [Subsingleton D] [Quiver.IsThin D] :
    FixedStar J X ≃ FixedRight J X D where
  toFun F := ⟨collapse J D ⋙ F.val, by
    rw [← Functor.assoc, inclRight_collapse]
    refine Eq.trans ?_ (congrArg (Functor.const D).obj F.property)
    exact Functor.ext_of_iso (Functor.constComp D WithTerminal.star F.val)
      (fun _ => rfl) (fun _ => rfl)⟩
  invFun G := ⟨insert J d ⋙ G.val, Functor.congr_obj G.property d⟩
  left_inv F := by
    apply Subtype.ext
    change insert J d ⋙ collapse J D ⋙ F.val = F.val
    rw [← Functor.assoc, insert_collapse, Functor.id_comp]
  right_inv G := by
    apply Subtype.ext
    change collapse J D ⋙ insert J d ⋙ G.val = G.val
    rw [← Functor.assoc, collapse_insert, Functor.id_comp]

variable {J X} [Subsingleton D] [Quiver.IsThin D]

theorem fixedEquiv_apply (F : FixedStar J X) :
    (fixedEquiv J d X F).val = collapse J D ⋙ F.val := rfl

theorem fixedEquiv_symm_apply (G : FixedRight J X D) :
    ((fixedEquiv J d X).symm G).val = insert J d ⋙ G.val := rfl

theorem fixedEquiv_naturality (f : I ⥤ J) (F : FixedStar J X) :
    (fixedEquiv I d X ⟨WithTerminal.map f ⋙ F.val, F.property⟩).val =
      Join.mapPair f (𝟭 D) ⋙ (fixedEquiv J d X F).val := by
  rw [fixedEquiv_apply, fixedEquiv_apply, ← Functor.assoc, ← Functor.assoc,
    collapse_naturality]

theorem fixedEquiv_symm_naturality (f : I ⥤ J) (G : FixedRight J X D) :
    ((fixedEquiv I d X).symm ⟨Join.mapPair f (𝟭 D) ⋙ G.val, G.property⟩).val =
      WithTerminal.map f ⋙ ((fixedEquiv J d X).symm G).val := by
  rw [fixedEquiv_symm_apply, fixedEquiv_symm_apply, ← Functor.assoc, ← Functor.assoc,
    insert_naturality]

end LeanFormalizations.Quasicategories.JoinWithTerminal
