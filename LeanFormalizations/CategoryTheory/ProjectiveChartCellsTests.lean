module

import LeanFormalizations.CategoryTheory.ProjectiveChartCellsObstruction
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.IsConnected

/-! Each color appears first at its singleton chart. At the common upper chart a natural
lift must still remember the color it was born with. Two differently tagged marks of that
color have the same old attaching map, but remain separately observable after attachment. -/

open CategoryTheory Limits LeanFormalizations.ProjectiveChartCells
namespace LeanFormalizations.ProjectiveChartCellsTests
noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev Rank := Set Bool
private def visible (a : Rank) (w : Bool × Bool) := w.1 ∈ a
private def birth (w : Bool × Bool) : Rank := {w.1}
private theorem occurs (a w) : visible a w ↔ birth w ⊆ a := Set.singleton_subset_iff.symm
private abbrev I := occurrences visible birth occurs
private abbrev A := birthAnchors visible birth occurs

private def D : Rank ⥤ Type where
  obj a := a
  map f := ↾fun i ↦ ⟨i.val, leOfHom f i.property⟩
private def X : Rank ⥤ Type where
  obj a := Bool × a
  map f := ↾fun x ↦ (x.1, ⟨x.2.val, leOfHom f x.2.property⟩)
private def Y : Rank ⥤ Type where
  obj a := { _b : Bool // a.Nonempty }
  map f := ↾fun x ↦ ⟨x.val, x.property.mono (leOfHom f)⟩
private def p : X ⟶ Y where app _ := ↾fun x ↦ ⟨x.1, ⟨x.2.val,x.2.property⟩⟩
private def x : D ⟶ X where app _ := ↾fun i ↦ (true,i)
private abbrev j : (Unit : Type) ⟶ Bool := ↾fun _ ↦ true
private def f : copies I Unit ⟶ D :=
  markMap (fun _ i ↦ ↾fun _ ↦ ⟨i.val.1,i.property⟩) (fun _ _ ↦ rfl)
private def valColor (a : Rank) (i : I.obj a) : Bool ⟶ Y.obj a :=
  ↾fun b ↦ ⟨if b then true else i.val.2, ⟨i.val.1,i.property⟩⟩
private def coloring : copies I Bool ⟶ Y := markMap valColor (fun _ _ ↦ rfl)
private abbrev T := pushout f (cell I j)
private abbrev old := pushout.inl f (cell I j)
private abbrev slots := pushout.inr f (cell I j)
private theorem fit : f ≫ (x ≫ p) = cell I j ≫ coloring := by
  ext a : 2
  apply Sigma.hom_ext; intro i
  change ι I Unit a i ≫ f.app a ≫ _ = ι I Unit a i ≫ (cell I j).app a ≫ _
  rw [ι_cell_assoc, f, ι_markMap_assoc, coloring, ι_markMap]; rfl
private def y : T ⟶ Y := pushout.desc (x ≫ p) coloring fit
private theorem sq : CommSq x old p y := ⟨(pushout.inl_desc ..).symm⟩
private abbrev hs (a : Rank) := (IsPushout.of_hasPushout f (cell I j)).map ((evaluation Rank (Type 0)).obj a)

-- At each rank j lifts against p. The new value has a preimage, but need not have a natural
-- preimage if its birth were not remembered.
private theorem hp (a : Rank) : HasLiftingProperty j (p.app a) := by
  constructor; intro u v s
  obtain ⟨k,hk⟩ := (v false).property
  let l : Bool ⟶ X.obj a := ↾fun b ↦ if b then u () else ((v false).val, ⟨k,hk⟩)
  refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl
  · apply ConcreteCategory.hom_ext; intro b; cases b
    · apply Subtype.ext; rfl
    · exact ConcreteCategory.congr_hom s.w ()
private abbrev lift := attachmentDiagonal f old slots hs sq A hp

private def point (a : Rank) (k tag : Bool) (h : k ∈ a) : T.obj a :=
  slots.app a (ι I Bool a ⟨(k,tag),h⟩ false)
private theorem point_map {a b : Rank} (g : a ⟶ b) (k tag : Bool) (h : k ∈ a) :
    T.map g (point a k tag h) = point b k tag (leOfHom g h) := by
  have e := congrArg (ι I Bool a ⟨(k,tag),h⟩ ≫ ·) (slots.naturality g).symm
  rw [ι_map_assoc] at e
  exact ConcreteCategory.congr_hom e false

-- Both original triangles, evaluated on elements rather than just on the diagram objects.
example (a : Rank) (k : a) : lift.app a (old.app a k) = (true,k) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (on_old f old slots hs sq A hp) a) k
private theorem readTag (a : Rank) (k tag : Bool) (h : k ∈ a) :
    (lift.app a (point a k tag h)).1 = tag := by
  have right := ConcreteCategory.congr_hom (NatTrans.congr_app (attachmentDiagonal_right f old slots hs sq A hp) a)
    (point a k tag h)
  have es := NatTrans.congr_app (pushout.inr_desc (x ≫ p) coloring fit) a
  have et := ConcreteCategory.congr_hom es (ι I Bool a ⟨(k,tag),h⟩ false)
  exact congrArg Subtype.val (right.trans (et.trans
    (ConcreteCategory.congr_hom (ι_markMap (I := I) (D := Y) valColor (fun _ _ ↦ rfl) a ⟨(k,tag),h⟩) false)))

-- The other coordinate is forced by naturality from the singleton. At the top alone the
-- lifting square would allow either color. Varying `tag` distinguishes repeated markings.
example (k tag : Bool) : lift.app Set.univ (point Set.univ k tag (Set.mem_univ _)) =
    (tag, ⟨k,Set.mem_univ _⟩) := by
  refine Prod.ext (readTag Set.univ k tag (Set.mem_univ _)) ?_
  let g := homOfLE (Set.subset_univ ({k} : Rank))
  let v := point {k} k tag (Set.mem_singleton k)
  have e := ConcreteCategory.congr_hom (lift.naturality g) v
  change lift.app _ (T.map g (point _ _ _ _)) = X.map g (lift.app _ v) at e
  rw [point_map] at e
  apply Subtype.ext
  exact (congrArg (fun x : X.obj Set.univ ↦ x.2.val) e).trans (lift.app {k} v).2.property

end
end LeanFormalizations.ProjectiveChartCellsTests
