module

public import LeanFormalizations.Quasicategories.SimplicialJoinRecognition
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.Join.Basic
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# The ordinary nerve preserves joins

For ordinary categories, compare the nerve of the categorical join with
the simplicial join of their nerves (HTT §1.2.8, p. 41). A mixed chain is
determined by its two blocks because each object in the first block has
exactly one arrow to each object in the second. The pure parts are
precisely the fibers of the interval coordinate. This gives the comparison by `UniqueMixedSimplices`.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace LeanFormalizations.Quasicategories

open SSet AugmentedSimplexCategory

noncomputable section

variable {C D E F : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} F]

-- A chain in the image on objects lifts strictly along a fully faithful functor.
private theorem lift_chain {n : ℕ} (G : C ⥤ D) [G.Full] [G.Faithful]
    (T : Fin (n + 1) ⥤ D) (h : ∀ k, ∃ x, G.obj x = T.obj k) :
    ∃ S : Fin (n + 1) ⥤ C, S ⋙ G = T := by
  choose o ho using h
  let f {k l : Fin (n + 1)} (a : k ⟶ l) :=
    G.preimage (eqToHom (ho k) ≫ T.map a ≫ eqToHom (ho l).symm)
  have hf : ∀ {k l : Fin (n + 1)} {a : k ⟶ l}, G.map (f a) ≍ T.map a := by
    intro k l a
    apply (conj_eqToHom_iff_heq _ _ (ho k) (ho l)).1
    exact G.map_preimage _
  exact ⟨_, CategoryTheory.Functor.Faithful.div_comp T G o ho @f @hf⟩

private theorem cancel_chain {n : ℕ} (G : C ⥤ D) [G.Faithful]
    (hi : Function.Injective G.obj) {S T : Fin (n + 1) ⥤ C}
    (h : S ⋙ G = T ⋙ G) : S = T := by
  refine CategoryTheory.Functor.ext (fun k ↦ hi (CategoryTheory.Functor.congr_obj h k)) ?_
  intro k l a
  apply G.map_injective
  rw [G.map_comp, G.map_comp, eqToHom_map, eqToHom_map]
  exact CategoryTheory.Functor.congr_hom h a

private theorem nerveMap_mono_of_injective (G : C ⥤ D) [G.Faithful]
    (hi : Function.Injective G.obj) : Mono (nerveMap G) := by
  have : ∀ d, Mono ((nerveMap G).app d) := by
    rintro ⟨⟨n⟩⟩
    apply (CategoryTheory.mono_iff_injective _).2
    intro a b e
    exact cancel_chain (n := n) G hi (S := a) (T := b) e
  exact NatTrans.mono_of_mono_app _

section OrdinalSum

variable {p q : ℕ}

private abbrev leftBlock (p q : ℕ) : Fin (p + 1) ⥤ Fin (p + q + 1 + 1) :=
  (SimplexCategory.toCat.map (inl' ⦋p⦌ ⦋q⦌)).toFunctor

private abbrev rightBlock (p q : ℕ) : Fin (q + 1) ⥤ Fin (p + q + 1 + 1) :=
  (SimplexCategory.toCat.map (inr' ⦋p⦌ ⦋q⦌)).toFunctor

private theorem leftBlock_val (i : Fin (p + 1)) :
    ((leftBlock p q).obj i).val = i.val := by
  change ((inl' ⦋p⦌ ⦋q⦌).toOrderHom i).val = _
  rw [inl'_eval]
  rfl

private theorem rightBlock_val (i : Fin (q + 1)) :
    ((rightBlock p q).obj i).val = p + 1 + i.val := by
  change ((inr' ⦋p⦌ ⦋q⦌).toOrderHom i).val = _
  rw [inr'_eval]
  rfl

private theorem block_lt (i : Fin (p + 1)) (j : Fin (q + 1)) :
    (leftBlock p q).obj i < (rightBlock p q).obj j := by
  rw [Fin.lt_def, leftBlock_val, rightBlock_val]
  omega

-- The join of two finite ordinals maps fully faithfully and bijectively
-- on objects to their ordinal sum, by the two standard block inclusions.
private def appendBlocks (p q : ℕ) :
    Join (Fin (p + 1)) (Fin (q + 1)) ⥤ Fin (p + q + 1 + 1) :=
  Join.mkFunctor (leftBlock p q) (rightBlock p q)
    { app := fun z ↦ homOfLE (block_lt z.1 z.2).le
      naturality := by intros; apply Subsingleton.elim }

private theorem append_injective (p q : ℕ) : Function.Injective (appendBlocks p q).obj := by
  rintro (i | i) (j | j) h
  · change (leftBlock p q).obj i = (leftBlock p q).obj j at h
    have hv := congrArg Fin.val h
    rw [leftBlock_val, leftBlock_val] at hv
    exact congrArg Join.left (Fin.ext hv)
  · exact ((block_lt i j).ne h).elim
  · exact ((block_lt j i).ne h.symm).elim
  · change (rightBlock p q).obj i = (rightBlock p q).obj j at h
    have hv := congrArg Fin.val h
    rw [rightBlock_val, rightBlock_val] at hv
    exact congrArg Join.right (Fin.ext (Nat.add_left_cancel hv))

private theorem append_surjective (p q : ℕ) : Function.Surjective (appendBlocks p q).obj := by
  intro z
  rcases block_cases ⦋p⦌ ⦋q⦌ z with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact ⟨.left i, hi⟩
  · exact ⟨.right j, hj⟩

private theorem append_faithful (p q : ℕ) : (appendBlocks p q).Faithful where
  map_injective := by
    rintro (i | i) (j | j) f g _
    · exact Subsingleton.elim (α := ULift (i ⟶ j)) f g
    · exact Subsingleton.elim _ _
    · exact (Join.false_of_right_to_left f).elim
    · exact Subsingleton.elim (α := ULift (i ⟶ j)) f g

private theorem append_full (p q : ℕ) : (appendBlocks p q).Full where
  map_surjective := by
    rintro (i | i) (j | j) f
    · have e : (leftBlock p q).obj i ≤ (leftBlock p q).obj j := leOfHom f
      rw [Fin.le_def, leftBlock_val, leftBlock_val] at e
      exact ⟨(Join.inclLeft _ _).map (homOfLE (show i ≤ j from e)), Subsingleton.elim _ _⟩
    · exact ⟨Join.edge i j, Subsingleton.elim _ _⟩
    · exact ((block_lt j i).not_ge (leOfHom f)).elim
    · have e : (rightBlock p q).obj i ≤ (rightBlock p q).obj j := leOfHom f
      rw [Fin.le_def, rightBlock_val, rightBlock_val, Nat.add_le_add_iff_left] at e
      exact ⟨(Join.inclRight _ _).map (homOfLE (show i ≤ j from e)), Subsingleton.elim _ _⟩

private theorem split_blocks (p q : ℕ) :
    ∃ S : Fin (p + q + 1 + 1) ⥤ Join (Fin (p + 1)) (Fin (q + 1)),
      S ⋙ appendBlocks p q = 𝟭 _ ∧ leftBlock p q ⋙ S = Join.inclLeft _ _ ∧
        rightBlock p q ⋙ S = Join.inclRight _ _ := by
  have : (appendBlocks p q).Faithful := append_faithful p q
  have : (appendBlocks p q).Full := append_full p q
  obtain ⟨S, hS⟩ := lift_chain (appendBlocks p q) (𝟭 _) (append_surjective p q)
  refine ⟨S, hS, ?_, ?_⟩
  · apply cancel_chain (appendBlocks p q) (append_injective p q)
    rw [CategoryTheory.Functor.assoc, hS]
    rfl
  · apply cancel_chain (appendBlocks p q) (append_injective p q)
    rw [CategoryTheory.Functor.assoc, hS]
    rfl

-- Even when the input categories have parallel arrows, the only new
-- arrows in their join are the unique ones from the first to the second.
private theorem mapPair_eq {A B : Type*} [Category* A] [Category* B]
    (a : A ⥤ C) (b : B ⥤ D) (T : Join A B ⥤ Join C D)
    (hl : Join.inclLeft A B ⋙ T = a ⋙ Join.inclLeft C D)
    (hr : Join.inclRight A B ⋙ T = b ⋙ Join.inclRight C D) :
    Join.mapPair a b = T := by
  have ho : ∀ x, (Join.mapPair a b).obj x = T.obj x := by
    rintro (x | y)
    · exact CategoryTheory.Functor.congr_obj hl.symm x
    · exact CategoryTheory.Functor.congr_obj hr.symm y
  refine CategoryTheory.Functor.ext ho ?_
  intro x y f
  induction f using Join.homInduction with
  | left x y g => exact CategoryTheory.Functor.congr_hom hl.symm g
  | right x y g => exact CategoryTheory.Functor.congr_hom hr.symm g
  | edge x y =>
    exact Subsingleton.elim (α := Join.left (a.obj x) ⟶ Join.right (b.obj y)) _ _

private theorem mixed_chain (a : Fin (p + 1) ⥤ C) (b : Fin (q + 1) ⥤ D) :
    ∃! t : Fin (p + q + 1 + 1) ⥤ Join C D,
      leftBlock p q ⋙ t = a ⋙ Join.inclLeft C D ∧
      rightBlock p q ⋙ t = b ⋙ Join.inclRight C D := by
  obtain ⟨S, hs, hl, hr⟩ := split_blocks p q
  refine ⟨S ⋙ Join.mapPair a b, ⟨?_, ?_⟩, ?_⟩
  · rw [← CategoryTheory.Functor.assoc, hl]
    rfl
  · rw [← CategoryTheory.Functor.assoc, hr]
    rfl
  · rintro t ⟨ht, ht'⟩
    have he : Join.mapPair a b = appendBlocks p q ⋙ t :=
      mapPair_eq a b _ ht ht'
    rw [he, ← CategoryTheory.Functor.assoc, hs]
    rfl

end OrdinalSum

/-- A mixed simplex of the nerve of a join is uniquely specified by
its restrictions to the two consecutive nonempty blocks. -/
theorem uniqueMixedSimplices_nerveJoin (C D : Type u) [Category.{v} C] [Category.{v} D] :
    UniqueMixedSimplices (nerveMap (Join.inclLeft C D)) (nerveMap (Join.inclRight C D)) := by
  intro p q x y
  let a : Fin (p + 1) ⥤ C := SSet.yonedaEquiv x
  let b : Fin (q + 1) ⥤ D := SSet.yonedaEquiv y
  obtain ⟨t, ⟨hl, hr⟩, hu⟩ := mixed_chain a b
  let s₀ : (nerve (Join C D)) _⦋p + q + 1⦌ := t
  refine ⟨SSet.yonedaEquiv.symm s₀, ⟨?_, ?_⟩, ?_⟩
  · apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact hl
  · apply SSet.yonedaEquiv.injective
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    exact hr
  · rintro s ⟨hs, hs'⟩
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    have l := congrArg SSet.yonedaEquiv hs
    have r := congrArg SSet.yonedaEquiv hs'
    rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp] at l r
    exact hu (SSet.yonedaEquiv s) ⟨l, r⟩

private def joinLabel : Join C D → Fin 2
  | .left _ => 0
  | .right _ => 1

private theorem joinLabel_mono {x y : Join C D} (f : x ⟶ y) : joinLabel x ≤ joinLabel y := by
  induction f using Join.homInduction with
  | left _ _ _ => exact le_rfl
  | right _ _ _ => exact le_rfl
  | edge _ _ => exact Fin.zero_le _

-- Work directly with the labels, so the interval has the same universe
-- as the nerve even when the object and arrow universes differ.
private def nerveJoinColor (C D : Type u) [Category.{v} C] [Category.{v} D] :
    nerve (Join C D) ⟶ Δ[1] where
  app _ := TypeCat.ofHom fun x ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.mkHom ⟨fun k ↦ joinLabel (x.obj k),
      fun _ _ h ↦ joinLabel_mono (x.map (homOfLE h))⟩)
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ a
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro k
    rfl

private theorem nerveJoinColor_left (C D : Type u) [Category.{v} C] [Category.{v} D] :
    nerveMap (Join.inclLeft C D) ≫ nerveJoinColor C D =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro k
  rfl

private theorem nerveJoinColor_right (C D : Type u) [Category.{v} C] [Category.{v} D] :
    nerveMap (Join.inclRight C D) ≫ nerveJoinColor C D =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro k
  rfl

private theorem label_eq {n : ℕ} (s : Δ[n] ⟶ nerve (Join C D)) (i : Fin 2)
    (h : s ≫ nerveJoinColor C D = SSet.const (stdSimplex.obj₀Equiv.symm i))
    (k : Fin (n + 1)) : joinLabel ((SSet.yonedaEquiv s).obj k) = i := by
  have e := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp] at e
  exact congrArg (fun z : (Δ[1] : SSet.{max u v}) _⦋n⦌ ↦ z k) e

private theorem lift_nerve_simplex {n : ℕ} (G : C ⥤ D) [G.Full] [G.Faithful]
    (s : Δ[n] ⟶ nerve D) (h : ∀ k, ∃ x, G.obj x = (SSet.yonedaEquiv s).obj k) :
    ∃ t, s = t ≫ nerveMap G := by
  obtain ⟨a, ha⟩ := lift_chain (n := n) G (SSet.yonedaEquiv s) h
  let b : (nerve C) _⦋n⦌ := a
  refine ⟨SSet.yonedaEquiv.symm b, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ha.symm

private theorem nerveJoinIso_exists (C D : Type u) [Category.{v} C] [Category.{v} D] :
    ∃ e : nerve (Join C D) ≅ simplicialJoin (nerve C) (nerve D),
      simplicialJoinInl _ _ ≫ e.inv = nerveMap (Join.inclLeft C D) ∧
      simplicialJoinInr _ _ ≫ e.inv = nerveMap (Join.inclRight C D) := by
  have h := uniqueMixedSimplices_nerveJoin C D
  obtain ⟨f, ⟨hf, hg⟩, _⟩ := h.existsUnique
  have : Mono (nerveMap (Join.inclLeft C D)) :=
    nerveMap_mono_of_injective _ (fun _ _ e ↦ Join.left.inj e)
  have : Mono (nerveMap (Join.inclRight C D)) :=
    nerveMap_mono_of_injective _ (fun _ _ e ↦ Join.right.inj e)
  have : IsIso f := by
    refine h.isIso (nerveJoinColor C D) (nerveJoinColor_left C D) (nerveJoinColor_right C D)
      ?_ ?_ f hf hg
    · intro n s hs
      apply lift_nerve_simplex
      intro k
      have e := label_eq s 0 hs k
      cases he : (SSet.yonedaEquiv s).obj k with
      | left x => exact ⟨x, rfl⟩
      | right y => rw [he] at e; exact (Fin.zero_ne_one e.symm).elim
    · intro n s hs
      apply lift_nerve_simplex
      intro k
      have e := label_eq s 1 hs k
      cases he : (SSet.yonedaEquiv s).obj k with
      | left x => rw [he] at e; exact (Fin.zero_ne_one e).elim
      | right y => exact ⟨y, rfl⟩
  exact ⟨(asIso f).symm, hf, hg⟩

/-- The ordinary nerve carries categorical joins to simplicial joins
(HTT §1.2.8, p. 41). Its inverse is the unique map extending both inclusions. -/
def nerveJoinIso (C D : Type u) [Category.{v} C] [Category.{v} D] :
    nerve (Join C D) ≅ simplicialJoin (nerve C) (nerve D) :=
  (nerveJoinIso_exists C D).choose

/-- The comparison on the left summand is the nerve of the left inclusion. -/
theorem nerveJoinIso_inl (C D : Type u) [Category.{v} C] [Category.{v} D] :
    simplicialJoinInl _ _ ≫ (nerveJoinIso C D).inv = nerveMap (Join.inclLeft C D) :=
  (nerveJoinIso_exists C D).choose_spec.1

/-- The comparison on the right summand is the nerve of the right inclusion. -/
theorem nerveJoinIso_inr (C D : Type u) [Category.{v} C] [Category.{v} D] :
    simplicialJoinInr _ _ ≫ (nerveJoinIso C D).inv = nerveMap (Join.inclRight C D) :=
  (nerveJoinIso_exists C D).choose_spec.2

/-- Naturality of the canonical comparison for simultaneous changes
of both categories by arbitrary functors. -/
theorem nerveJoinIso_naturality (f : C ⥤ E) (g : D ⥤ F) :
    nerveMap (Join.mapPair f g) ≫ (nerveJoinIso E F).hom =
      (nerveJoinIso C D).hom ≫ simplicialJoinBifunctor.map (nerveMap f ×ₘ nerveMap g) := by
  have h : UniqueMixedSimplices
      (nerveMap f ≫ nerveMap (Join.inclLeft E F))
      (nerveMap g ≫ nerveMap (Join.inclRight E F)) := by
    intro p q x y
    simpa only [Category.assoc] using
      uniqueMixedSimplices_nerveJoin E F (x ≫ nerveMap f) (y ≫ nerveMap g)
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine h.existsUnique.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [← Category.assoc, nerveJoinIso_inl]
    rfl
  · rw [← Category.assoc, nerveJoinIso_inr]
    rfl
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, nerveJoinIso_inl]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, nerveJoinIso_inr]

end

end LeanFormalizations.Quasicategories
