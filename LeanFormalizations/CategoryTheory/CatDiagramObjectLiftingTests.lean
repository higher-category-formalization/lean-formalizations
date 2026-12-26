module

import LeanFormalizations.CategoryTheory.CatDiagramObjectLiftingRanked
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! Duplicate labels above a moving full chart, with two parallel original Homs. On
another diagram the two transitions act differently on the same duplicates, so two
componentwise lifts cannot be chosen naturally. -/

open CategoryTheory Limits LeanFormalizations.CatDiagramObjectLifting
open WalkingParallelPair WalkingParallelPairHom
namespace LeanFormalizations.CatDiagramObjectLiftingTests
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev K := Cat.of WalkingParallelPair
private abbrev tagged (C : Cat.{0,0}) := Cat.of (InducedCategory C (Prod.fst : C × Bool → C))
private abbrev forget (C : Cat.{0,0}) : tagged C ⟶ C := (inducedFunctor (Prod.fst : C × Bool → C)).toCatHom
private theorem forget_trivial (C : Cat.{0,0}) : trivial (forget C) :=
  ⟨fun z ↦ ⟨(z,true),rfl⟩,
    (Functor.FullyFaithful.ofFullyFaithful (inducedFunctor (Prod.fst : C × Bool → C))).map_bijective⟩
private def retag {C D : Cat.{0,0}} (f : C ⟶ D) (tag : C × Bool → Bool) : tagged C ⟶ tagged D :=
  (show tagged C ⥤ tagged D from {
    obj z := (f.toFunctor.obj z.1,tag z)
    map g := InducedCategory.homMk (f.toFunctor.map g.hom)
    map_id z := InducedCategory.hom_ext (f.toFunctor.map_id z.1)
    map_comp g h := InducedCategory.hom_ext (f.toFunctor.map_comp g.hom h.hom) }).toCatHom

private def rank : K → Bool | .zero => false | .one => true
private abbrev B := Ranked.lower rank
private def X : Bool ⥤ Cat where
  obj j := tagged (B.obj j)
  map g := retag (B.map g) Prod.snd
  map_id _ := rfl
  map_comp _ _ := rfl
private def p : X ⟶ B where
  app j := forget (B.obj j)
  naturality _ _ _ := rfl
private abbrev tag (k : K) := !rank k
private def chooseBorn (k : K) : X.obj (rank k) := (Ranked.first rank k,tag k)
private abbrev o := Ranked.propagate rank (U := X ⋙ Cat.objects) chooseBorn
private theorem right : o ≫ objects p = objects (𝟙 B) :=
  Ranked.propagate_right rank (objects p) (objects (𝟙 B)) chooseBorn (fun _ ↦ rfl)
private instance (a : Bool) : (p.app a).toFunctor.Full := ⟨fun {x y} ↦ ((forget_trivial _).2 x y).surjective⟩
private instance (a : Bool) : (p.app a).toFunctor.Faithful := ⟨fun {x y} ↦ ((forget_trivial _).2 x y).injective⟩
private abbrev d := diagonal o right
private abbrev lo : B.obj true := ⟨zero,by decide⟩
private abbrev hi : B.obj true := ⟨one,by decide⟩
private def edge (f : zero ⟶ one) : lo ⟶ hi := ObjectProperty.homMk f

-- The chosen lift does not use a single default tag. The source was propagated from the
-- proper lower chart, while the target is newly present.
example : ((d.app true).toFunctor.obj lo).2 = true ∧ ((d.app true).toFunctor.obj hi).2 = false := ⟨rfl,rfl⟩
private theorem read_edge (f : zero ⟶ one) : ((d.app true).toFunctor.map (edge f)).hom.hom = f := by
  have h := Functor.congr_hom
    (congrArg Cat.Hom.toFunctor (NatTrans.congr_app (diagonal_right o right) true)) (edge f)
  change _ = 𝟙 _ ≫ edge f ≫ 𝟙 _ at h
  simp only [Category.id_comp, Category.comp_id] at h
  exact congrArg (fun g : lo ⟶ hi ↦ g.hom) h

example : (d.app true).toFunctor.map (edge left) ≠
    (d.app true).toFunctor.map (edge WalkingParallelPairHom.right) := by
  intro h
  have eq := (read_edge left).symm.trans
    ((congrArg (fun g ↦ g.hom.hom) h).trans (read_edge WalkingParallelPairHom.right))
  cases eq

-- The original nonidentity arrow is included in the full chart; there is no reverse
-- arrow whose ranks violate the filtration.
example {x y : K} (f : x ⟶ y) : rank x ≤ rank y := by
  change WalkingParallelPairHom x y at f
  cases f <;> first | exact le_rfl | exact Bool.false_le _

private abbrev oldDiagram := (Functor.const Bool).obj (B.obj false)
private def oldIncl : oldDiagram ⟶ B where
  app a := B.map (homOfLE (Bool.false_le a))
  naturality _ _ _ := by rw [← B.map_comp]; exact Category.id_comp _
private def oldTagged : oldDiagram ⟶ X where
  app a := (show B.obj false ⥤ X.obj a from {
    obj z := ((oldIncl.app a).toFunctor.obj z, true)
    map g := InducedCategory.homMk ((oldIncl.app a).toFunctor.map g)
    map_id z := InducedCategory.hom_ext ((oldIncl.app a).toFunctor.map_id z)
    map_comp g h := InducedCategory.hom_ext ((oldIncl.app a).toFunctor.map_comp g h) }).toCatHom
  naturality _ _ _ := rfl
private theorem old_triangle : objects oldIncl ≫ o = objects oldTagged := by
  apply NatTrans.ext; funext a; apply ConcreteCategory.hom_ext; intro z
  have h : rank z.obj = false := le_antisymm z.property (Bool.false_le _)
  change (_, !rank z.obj) = (_, true)
  rw [h]; rfl

-- A nonempty old diagram is fixed by this *relative* lift, at every rank, while the two
-- parallel arrows into the new object remain distinct as checked above.
example : oldIncl ≫ d = oldTagged ∧ d ≫ p = 𝟙 B := by
  have sq : CommSq oldTagged oldIncl p (𝟙 B) := ⟨rfl⟩
  exact ⟨diagonal_left o right sq old_triangle, diagonal_right o right⟩

namespace Mixed
-- The upper test category has two copies of every old label, with the actual nonthin
-- Homs. One index transition swaps the copies over `one` but fixes the old label `zero`.
private def twist (z : K × Bool) : Bool := match z.1 with | .zero => z.2 | .one => !z.2
private abbrev swap := retag (𝟙 K) twist
private abbrev pair := parallelPair (𝟙 (tagged K)) swap
private abbrev base : WalkingParallelPair ⥤ Cat.{0,0} := (Functor.const _).obj K
private abbrev old : WalkingParallelPair ⥤ Cat.{0,0} := (Functor.const _).obj (testCat.{0} Unit)
private abbrev atZero := ((Functor.const (testCat.{0} Unit)).obj (zero : K)).toCatHom
private abbrev inc : old ⟶ base := (Functor.const _).map atZero
private def proj : pair ⟶ base where
  app | .zero => forget K | .one => forget K
  naturality a b h := by
    change WalkingParallelPairHom a b at h
    cases h with | id a => cases a <;> rfl | left => rfl | right => rfl
private theorem proj_trivial : trivial.functorCategory WalkingParallelPair proj := fun j ↦ by
  cases j <;> exact forget_trivial K
private def sec : K ⟶ tagged K :=
  (show K ⥤ tagged K from {
    obj z := (z,true)
    map f := InducedCategory.homMk f }).toCatHom
private def pinned : old ⟶ pair where
  app | .zero => atZero ≫ sec | .one => atZero ≫ sec
  naturality a b h := by
    change WalkingParallelPairHom a b at h
    cases h with | id a => cases a <;> rfl | left => rfl | right => rfl
private theorem square : CommSq pinned inc proj (𝟙 base) := by
  constructor; apply NatTrans.ext; funext j; cases j <;> rfl

-- On either component the same section supplies both triangles of this particular square.
example (j : WalkingParallelPair) : ∃ l : base.obj j ⟶ pair.obj j,
    inc.app j ≫ l = pinned.app j ∧ l ≫ proj.app j = 𝟙 _ := by cases j <;> exact ⟨sec,rfl,rfl⟩

private theorem impossible (l : base ⟶ pair) (hr : l ≫ proj = 𝟙 base) : False := by
  let z : K × Bool := (l.app zero).toFunctor.obj one
  have h := Functor.congr_obj (congrArg Cat.Hom.toFunctor (NatTrans.congr_app hr zero)) one
  change z.1 = one at h
  have hl := Functor.congr_obj (congrArg Cat.Hom.toFunctor (l.naturality left)) one
  have hr' := Functor.congr_obj (congrArg Cat.Hom.toFunctor (l.naturality WalkingParallelPairHom.right)) one
  have conflict := congrArg Prod.snd (hl.symm.trans hr')
  change z.2 = twist z at conflict
  rw [twist, h] at conflict
  cases e : z.2 <;> simp [e] at conflict

-- Both the categorical square and the corresponding projective *object* test really fail.
example : ¬ (trivial.functorCategory WalkingParallelPair).llp inc ∧
    ¬ ((MorphismProperty.epimorphisms (Type 0)).functorCategory WalkingParallelPair).llp (objects inc) := by
  have hn : ¬ (trivial.functorCategory WalkingParallelPair).llp inc := by
    intro h; let _ := h proj proj_trivial
    exact impossible square.lift square.fac_right
  exact ⟨hn, fun h ↦ hn ((projective_iff inc).2 h)⟩
end Mixed

end
end LeanFormalizations.CatDiagramObjectLiftingTests
