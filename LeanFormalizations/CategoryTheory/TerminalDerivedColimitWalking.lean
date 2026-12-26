module

public import LeanFormalizations.CategoryTheory.TerminalDerivedColimitClasses
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The target of HTT A.3.5.10 for a single marked rank

Give the walking arrow the constant rank in `Fin 1` and mark its forward arrow. The
mark belongs to the full lower chart. Its classifier is an isomorphism onto that chart,
so attaching one interval gives back the interval. In the localization at categorical equivalences the derived colimit is isomorphic
to this interval, not to the old category: the interval has one object class and the
walking arrow has two.

This tests the two targets in [HTT A.3.5.10, printed p. 895](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=913):
the displayed `C[W⁻¹]` and the `C` named immediately afterwards. The calculation is
independent of which admissible interval is chosen in A.3.5.1.
-/

@[expose] public section
open CategoryTheory Limits HomotopicalAlgebra

namespace LeanFormalizations.TerminalDerivedColimit.SetEnriched

set_option backward.isDefEq.respectTransparency false in
/-- Lifting the inversion against a fully faithful functor needs no new objects. -/
theorem invert_lifts {X Y : Cat.{0,0}} (p : X ⟶ Y) [p.toFunctor.Full] [p.toFunctor.Faithful] :
    HasLiftingProperty invert p := by
  constructor
  intro a b sq
  have e : a.toFunctor ⋙ p.toFunctor = invert.toFunctor ⋙ b.toFunctor :=
    congrArg Cat.Hom.toFunctor sq.w
  let h (z : Codiscrete Bool) : p.toFunctor.obj (a.toFunctor.obj z.as) = b.toFunctor.obj z :=
    Functor.congr_obj e z.as
  let bm := b.toFunctor.copyObj (fun z ↦ p.toFunctor.obj (a.toFunctor.obj z.as))
    (fun z ↦ eqToIso (h z).symm)
  let k : Codiscrete Bool ⥤ X := {
    obj := fun z ↦ a.toFunctor.obj z.as
    map := fun f ↦ p.toFunctor.preimage (bm.map f)
    map_id := fun z ↦ p.toFunctor.map_injective <|
      (p.toFunctor.map_preimage _).trans ((bm.map_id z).trans (p.toFunctor.map_id _).symm)
    map_comp := fun f g ↦ p.toFunctor.map_injective (by
      rw [p.toFunctor.map_preimage, bm.map_comp, p.toFunctor.map_comp,
        p.toFunctor.map_preimage, p.toFunctor.map_preimage]) }
  refine CommSq.HasLift.mk' ⟨k.toCatHom, Cat.Hom.ext ?_, Cat.Hom.ext ?_⟩
  · refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun x y f ↦ ?_
    apply p.toFunctor.map_injective
    change p.toFunctor.map (p.toFunctor.preimage (bm.map (invert.toFunctor.map f))) = _
    rw [Functor.map_preimage]
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    exact (Functor.congr_hom e f).symm
  · refine CategoryTheory.Functor.ext h fun x y f ↦ ?_
    exact p.toFunctor.map_preimage (bm.map f)

/-- In the set-enriched model this gives the required cofibration: its lifting property
holds against *every* categorical equivalence, in particular every trivial fibration. -/
theorem invert_llp : equivalences.llp invert := by
  intro X Y p hp
  let _ : p.toFunctor.IsEquivalence := hp
  exact invert_lifts p

/-- The canonical inversion itself is an allowed first leg, with identity second leg,
for any model on `Cat` having the original weak equivalences. -/
theorem invert_cofibration [ModelCategory Cat.{0,0}]
    (weak : ∀ {X Y : Cat.{0,0}} (p : X ⟶ Y) [WeakEquivalence p], equivalences p) : Cofibration invert := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro X Y p hp
  let _ := ((mem_trivialFibrations_iff _).1 hp).2
  exact invert_llp p (weak p)

/-- The one-point rank poset; its only chart contains both original objects. -/
abbrev Rank := Fin 1

/-- Both objects have the only rank. -/
def objectRank (_ : arrow) : Rank := 0

attribute [local instance] enrichedCategoryTypeOfCategory in
/-- The off-order Hom condition of A.3.5.7 holds: there are no off-order pairs of ranks. -/
def filtration (x y : arrow) (h : ¬ objectRank x ≤ objectRank y) :
    IsInitial (x ⟶[Type] y) := (h (le_refl 0)).elim

/-- The singleton marking classifies the forward arrow by the identity walking functor. -/
def globalMark (_ : Unit) : arrow ⟶ arrow := 𝟙 _

/-- Full lower chart of the walking arrow for the constant rank zero. -/
abbrev Lower (r : Rank) := {x : Bool // objectRank x ≤ r}

/-- The classifier of the original forward arrow, considered in the full lower chart. -/
def classifier (r : Rank) : arrow ⟶ Cat.of (Lower r) :=
  (show Bool ⥤ Lower r from { obj x := ⟨x, Fin.zero_le r⟩, map f := homOfLE (leOfHom f) }).toCatHom

/-- In the unique chart the classifier includes all objects and all original Homs strictly. -/
def chartIso (r : Rank) : arrow ≅ Cat.of (Lower r) where
  hom := classifier r
  inv := (show Lower r ⥤ Bool from { obj x := x.val, map f := homOfLE (leOfHom f) }).toCatHom
  hom_inv_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun (x y : Bool) _ ↦ Subsingleton.elim (α := x ⟶ y) _ _))
  inv_hom_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun _ ↦ rfl)
    (fun (x y : Lower r) _ ↦ Subsingleton.elim (α := x ⟶ y) _ _))

/-- The local classifier restricts the specified global functor, not just its endpoints. -/
theorem classifier_original (r : Rank) (w : Unit) : classifier r ≫ (chartIso r).inv = globalMark w :=
  (chartIso r).hom_inv_id

/-- Index exactly those marks whose two endpoints lie in the lower chart. -/
abbrev Visible (r : Rank) := {w : Unit // objectRank ((globalMark w).toFunctor.obj false) ≤ r ∧
  objectRank ((globalMark w).toFunctor.obj true) ≤ r}

instance (r : Rank) : Unique (Visible r) where
  default := ⟨(), Fin.zero_le r, Fin.zero_le r⟩
  uniq _ := Subsingleton.elim _ _

/-- The singleton copower uses the identity injection on the actual marked shape. -/
def oneCopy (I : Type) (B : Cat.{0,0}) : Cofan (fun _ : I ↦ B) := Cofan.mk B (fun _ ↦ 𝟙 B)

/-- The same copower computes the global one-mark sum and its local visible copy. -/
def oneCopyIsColimit (I : Type) [Unique I] (B : Cat.{0,0}) : IsColimit (oneCopy I B) :=
  Cofan.IsColimit.mk _ (fun s ↦ s.inj default)
    (fun s i ↦ by rw [Subsingleton.elim i default]; exact Category.id_comp _)
    (fun _ m h ↦ (Category.id_comp m).symm.trans (h default))

/-- The local attachment retains the old leg and the leg of the single interval. -/
theorem chartAttachment (r : Rank) {E : Cat.{0,0}} (j : arrow ⟶ E) :
    IsPushout (classifier r) j ((chartIso r).inv ≫ j) (𝟙 E) := by
  change IsPushout (chartIso r).hom j _ _
  exact IsPushout.of_horiz_isIso ⟨by simp⟩

/-- Globally the mark is the identity classifier, so the very same `E` is the pushout. -/
theorem globalAttachment {E : Cat.{0,0}} (j : arrow ⟶ E) : IsPushout (𝟙 arrow) j j (𝟙 E) :=
  IsPushout.of_id_fst

/-- With one visible mark the copower map into the old chart is the original classifier. -/
theorem copower_classifier (r : Rank) :
    (oneCopyIsColimit (Visible r) arrow).desc (Cofan.mk (Cat.of (Lower r)) (fun _ : Visible r ↦ classifier r)) =
      classifier r := rfl

/-- The map of copowers is the chosen interval map, even with the chart-dependent visible index. -/
theorem copower_interval (r : Rank) {E : Cat.{0,0}} (j : arrow ⟶ E) :
    (oneCopyIsColimit (Visible r) arrow).desc (Cofan.mk E (fun i : Visible r ↦ j ≫ (oneCopy (Visible r) E).inj i)) = j :=
  Category.comp_id _

/-- For the global singleton mark the copower leg to the walking arrow is its identity classifier. -/
theorem global_classifier :
    (oneCopyIsColimit Unit arrow).desc (Cofan.mk arrow globalMark) = 𝟙 arrow := rfl

/-- The map of global singleton copowers is the chosen interval factor. -/
theorem global_interval {E : Cat.{0,0}} (j : arrow ⟶ E) :
    (oneCopyIsColimit Unit arrow).desc (Cofan.mk E (fun i ↦ j ≫ (oneCopy Unit E).inj i)) = j :=
  Category.comp_id _

/-- The original full lower inclusions are identity on the underlying walking objects and Homs. -/
def lowerMap {r s : Rank} (_ : r ≤ s) : Cat.of (Lower r) ⟶ Cat.of (Lower s) :=
  (chartIso r).inv ≫ (chartIso s).hom

/-- Arbitrary choices of the actual local attachments; no colimit comparison is a field. -/
structure Charts {E : Cat.{0,0}} (j : arrow ⟶ E) where
  stage : Rank → Cat.{0,0}
  old (r : Rank) : Cat.of (Lower r) ⟶ stage r
  slot (r : Rank) : E ⟶ stage r
  square (r : Rank) : IsPushout (classifier r) j (old r) (slot r)

namespace Charts
variable {E : Cat.{0,0}} {j : arrow ⟶ E}

/-- A concrete choice of the local pushouts for every interval. -/
def standard (j : arrow ⟶ E) : Charts j where
  stage _ := E
  old r := (chartIso r).inv ≫ j
  slot _ := 𝟙 _
  square r := chartAttachment r j

variable (S : Charts j)

instance (r : Rank) : IsIso (S.slot r) :=
  (S.square r).isIso_inr_of_isIso (show IsIso (chartIso r).hom from inferInstance)

/-- Maps between the pushouts induced by changing the bound. -/
noncomputable def diagram : Rank ⥤ Cat.{0,0} where
  obj := S.stage
  map {r s} _ := inv (S.slot r) ≫ S.slot s
  map_comp _ _ := by simp

@[reassoc] theorem slot_map {r s : Rank} (f : r ⟶ s) : S.slot r ≫ S.diagram.map f = S.slot s := by
  exact IsIso.hom_inv_id_assoc (S.slot r) (S.slot s)

set_option backward.isDefEq.respectTransparency false in
/-- The other defining pushout leg agrees with inclusion of the original full lower chart. -/
@[reassoc] theorem old_map {r s : Rank} (f : r ⟶ s) :
    S.old r ≫ S.diagram.map f = lowerMap (leOfHom f) ≫ S.old s := by
  apply (cancel_epi (chartIso r).hom).mp
  simp only [lowerMap, Iso.hom_inv_id_assoc, Category.assoc]
  change classifier r ≫ S.old r ≫ _ = classifier s ≫ S.old s
  rw [← Category.assoc, (S.square r).w, Category.assoc, slot_map, (S.square s).w]

variable {H D : Type*} [Category* H] [Category* D]
    (Q : Cat.{0,0} ⥤ H) [Q.IsLocalization equivalences]
    (L : (Rank ⥤ Cat.{0,0}) ⥤ D) [L.IsLocalization (equivalences.functorCategory Rank)]
    (LF : D ⥤ H) (α : L ⋙ LF ⟶ colim ⋙ Q) [LF.IsLeftDerivedFunctor α (equivalences.functorCategory Rank)]

/-- The derived colimit of the actual local pushouts is the attached interval after localization. -/
noncomputable def toInterval : LF.obj (L.obj S.diagram) ≅ Q.obj E :=
  atTerminal isTerminalTop equivalences Q L LF α S.diagram ≪≫ Q.mapIso (asIso (S.slot ⊤)).symm

/-- Positive comparison with any independently chosen original global pushout. -/
noncomputable def toGlobal {G : Cat.{0,0}} {old : arrow ⟶ G} {slot : E ⟶ G}
    (h : IsPushout (𝟙 arrow) j old slot) : LF.obj (L.obj S.diagram) ≅ Q.obj G := by
  let _ := h.isIso_inr_of_isIso
  exact S.toInterval Q L LF α ≪≫ Q.mapIso (asIso slot)

/-- The displayed ordinary colimit isomorphism uses the same chosen global attachment. -/
noncomputable def colimitToGlobal {G : Cat.{0,0}} {old : arrow ⟶ G} {slot : E ⟶ G}
    (h : IsPushout (𝟙 arrow) j old slot) : colimit S.diagram ≅ G := by
  let _ := h.isIso_inr_of_isIso
  exact (evaluationIso isTerminalTop).app S.diagram ≪≫ (asIso (S.slot ⊤)).symm ≪≫ asIso slot

set_option backward.isDefEq.respectTransparency false in
/-- It is the displayed ordinary isomorphism *via the derived counit* that exhibits
`C[W⁻¹]` as the derived colimit in this example. -/
theorem toGlobal_hom {G : Cat.{0,0}} {old : arrow ⟶ G} {slot : E ⟶ G} (h : IsPushout (𝟙 arrow) j old slot) :
    (S.toGlobal Q L LF α h).hom = α.app S.diagram ≫ Q.map (S.colimitToGlobal h).hom := by
  simp only [toGlobal, colimitToGlobal, toInterval, atTerminal_hom, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rfl

include α in
/-- For any admissible interval (indeed any weak equivalence `E ⟶ interval`) the *old*
walking arrow cannot be the value of the derived colimit, even by an unspecified isomorphism. -/
theorem not_old (w : E ⟶ interval) (hw : equivalences w) :
    ¬ Nonempty (LF.obj (L.obj S.diagram) ≅ Q.obj arrow) := by
  rintro ⟨e⟩
  let _ := Localization.inverts Q equivalences w hw
  exact not_iso Q ⟨e.symm ≪≫ S.toInterval Q L LF α ≪≫ asIso (Q.map w)⟩

end Charts

/-- The canonical witness has a genuine interval factorization: `invert` followed by the
identity of the walking isomorphism. No unknown model category or derived functor is an input. -/
theorem singleton_targets :
    let W := equivalences.{0,0}
    let WJ := W.functorCategory Rank
    let F := (colim : (Rank ⥤ Cat.{0,0}) ⥤ Cat.{0,0}) ⋙ W.Q
    letI := hasPointwise (C := Cat.{0,0}) (J := Rank) isTerminalTop W W.Q
    let T := (F.totalLeftDerived WJ.Q WJ).obj (WJ.Q.obj (Charts.standard invert).diagram)
    Nonempty (T ≅ W.Q.obj interval) ∧ ¬ Nonempty (T ≅ W.Q.obj arrow) := by
  dsimp only
  let W := equivalences.{0,0}
  let WJ := W.functorCategory Rank
  let F := (colim : (Rank ⥤ Cat.{0,0}) ⥤ Cat.{0,0}) ⋙ W.Q
  let _ := hasPointwise (J := Rank) isTerminalTop W W.Q
  let S := Charts.standard invert
  let α := F.totalLeftDerivedCounit WJ.Q WJ
  exact ⟨⟨S.toGlobal W.Q WJ.Q _ α (globalAttachment invert)⟩,
    S.not_old W.Q WJ.Q _ α (𝟙 interval) (inferInstanceAs (Functor.IsEquivalence (𝟭 _)))⟩

end LeanFormalizations.TerminalDerivedColimit.SetEnriched
