module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers

/-!
# Collapsing a full block in a category with one extra object

In the [description of Q in HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L261-L283)
the initial block of a cone collapses to a point. This module computes
the ordinary categorical pushout needed in each simplicial degree. Its
forward arrows form the quotient of the mixed arrows by precomposition.
For the thickened ordinal this quotient is presented in
`MixedPathQuotient`. Passage to coherent realization is a separate step.
-/

public section

open CategoryTheory Limits

universe u

namespace LeanFormalizations.Quasicategories.MixedCategoryPushout

variable {A B P M : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory P]
  {j : A ⥤ B} {t : B} {β : ∀ i, (j.obj i ⟶ t) → M}

/-- Conditions on the inclusion of the initial block and the remaining object. -/
structure Block (j : A ⥤ B) (t : B) : Prop where
  cover : Function.Bijective (Sum.elim j.obj (fun _ : Unit ↦ t))
  back : ∀ i, (t ⟶ j.obj i) → False
  endo : Subsingleton (t ⟶ t)

private theorem Block.cases (h : Block j t) {motive : B → Prop} (x : B)
    (left : ∀ i, motive (j.obj i)) (right : motive t) : motive x := by
  obtain ⟨i | _, rfl⟩ := h.cover.surjective x
  · exact left i
  · exact right

/-- A presentation of the forward arrows by mixed arrows. Surjectivity
ensures uniqueness of the factorization in `desc`. -/
structure Presentation {j : A ⥤ B} {t : B} (β : ∀ i, (j.obj i ⟶ t) → M) : Prop where
  compat : ∀ i k (a : j.obj i ⟶ j.obj k) (b : j.obj k ⟶ t), β i (a ≫ b) = β k b
  onto : ∀ m, ∃ i b, β i b = m
  desc : ∀ (Z : Type u) (φ : ∀ i, (j.obj i ⟶ t) → Z),
    (∀ i k (a : j.obj i ⟶ j.obj k) (b : j.obj k ⟶ t), φ i (a ≫ b) = φ k b) →
    ∃ g : M → Z, ∀ i b, g (β i b) = φ i b

/-- The values of a collapse functor, with endpoint transports explicit. -/
structure Collapses {j : A ⥤ B} {t : B} (β : ∀ i, (j.obj i ⟶ t) → M)
    (π : B ⥤ WalkingParallelFamily M) : Prop where
  left : ∀ i, π.obj (j.obj i) = .zero
  right : π.obj t = .one
  internal : ∀ i k (a : j.obj i ⟶ j.obj k),
    π.map a = eqToHom ((left i).trans (left k).symm)
  mixed : ∀ i (b : j.obj i ⟶ t), π.map b =
    eqToHom (left i) ≫ WalkingParallelFamily.Hom.line (β i b) ≫ eqToHom right.symm

/-- A collapse sends each mixed arrow to the line of its class. -/
theorem exists_collapse (h : Block j t) (q : Presentation β) :
    ∃ π : B ⥤ WalkingParallelFamily M, Collapses β π := by
  let e := Equiv.ofBijective _ h.cover
  let obj : A ⊕ Unit → WalkingParallelFamily M := Sum.elim (fun _ ↦ .zero) (fun _ ↦ .one)
  let p := obj ∘ e.symm
  have l (i : A) : p (j.obj i) = .zero := congrArg obj (e.symm_apply_apply (.inl i))
  have r : p t = .one := congrArg obj (e.symm_apply_apply (.inr ()))
  let H (x y : B) := (x ⟶ y) → (p x ⟶ p y)
  let m : ∀ a b, H (e a) (e b) := by
    rintro (i | _) (k | _)
    · exact fun _ ↦ eqToHom ((l i).trans (l k).symm)
    · exact fun b ↦ eqToHom (l i) ≫ WalkingParallelFamily.Hom.line (β i b) ≫ eqToHom r.symm
    · exact fun a ↦ (h.back k a).elim
    · exact fun _ ↦ 𝟙 _
  -- Extend the four cases to all pairs of objects using the given bijection.
  let f : ∀ x y, H x y := Equiv.piCongrLeft (fun x ↦ ∀ y, H x y) e
    (fun a ↦ Equiv.piCongrLeft (H (e a)) e (m a))
  have hf (a b) : f (e a) (e b) = m a b := by
    unfold f
    rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
  have fl (i k : A) (a : j.obj i ⟶ j.obj k) :
      f _ _ a = eqToHom ((l i).trans (l k).symm) :=
    congrFun (hf (.inl i) (.inl k)) a
  have fm (i : A) (b : j.obj i ⟶ t) :
      f _ _ b = eqToHom (l i) ≫ WalkingParallelFamily.Hom.line (β i b) ≫ eqToHom r.symm :=
    congrFun (hf (.inl i) (.inr ())) b
  have fr (a : t ⟶ t) : f _ _ a = 𝟙 _ := congrFun (hf (.inr ()) (.inr ())) a
  have fi (x : B) : f _ _ (𝟙 x) = 𝟙 (p x) := by
    obtain ⟨i | _, rfl⟩ := h.cover.surjective x
    · exact fl i i _
    · exact fr _
  have fc (x y z : B) (a : x ⟶ y) (b : y ⟶ z) :
      f _ _ (a ≫ b) = f _ _ a ≫ f _ _ b := by
    induction x using h.cases <;> induction y using h.cases <;> induction z using h.cases
    · simp only [fl, eqToHom_trans]
    · simp only [fm, fl, q.compat, eqToHom_trans_assoc]
    · exact (h.back _ b).elim
    · simp only [h.endo.elim b (𝟙 t), Category.comp_id, fr]
    · exact (h.back _ a).elim
    · exact (h.back _ a).elim
    · exact (h.back _ b).elim
    · simp only [fr, Category.comp_id]
  exact ⟨⟨p, fun {_ _} ↦ f _ _, fi, fun {x y z} ↦ fc x y z⟩, l, r, fl, fm⟩

variable {π : B ⥤ WalkingParallelFamily M} {C : Type u} [SmallCategory C]

/-- Every functor constant on the initial block factors through the collapse.
Its action on the mixed arrows determines the map out of the quotient. -/
theorem Collapses.desc (c : Collapses β π) (h : Block j t) (q : Presentation β)
    (F : B ⥤ C) (x : C) (e : ∀ i, F.obj (j.obj i) = x)
    (he : ∀ i k (a : j.obj i ⟶ j.obj k), F.map a = eqToHom ((e i).trans (e k).symm)) :
    ∃ G : WalkingParallelFamily M ⥤ C, π ⋙ G = F ∧ G.obj .zero = x := by
  let φ (i : A) (b : j.obj i ⟶ t) := eqToHom (e i).symm ≫ F.map b
  obtain ⟨g, hg⟩ := q.desc (x ⟶ F.obj t) φ (by
    intro i k a b
    simp only [φ, Functor.map_comp, he, eqToHom_trans_assoc])
  let G := parallelFamily g
  have l (i : A) : (π ⋙ G).obj (j.obj i) = F.obj (j.obj i) :=
    (congrArg G.obj (c.left i)).trans (e i).symm
  have r : (π ⋙ G).obj t = F.obj t := congrArg G.obj c.right
  have obj (y : B) : (π ⋙ G).obj y = F.obj y := by
    obtain ⟨i | _, rfl⟩ := h.cover.surjective y
    · exact l i
    · exact r
  refine ⟨G, CategoryTheory.Functor.ext obj ?_, rfl⟩
  intro y z
  induction y using h.cases <;> induction z using h.cases <;> intro a
  · simp only [Functor.comp_obj, Functor.comp_map, c.internal, eqToHom_map, he, eqToHom_trans]
  · simp only [G, Functor.comp_obj, parallelFamily_obj_zero, parallelFamily_obj_one,
      Functor.comp_map, c.mixed, Functor.map_comp, eqToHom_map,
      parallelFamily_map_left, hg, φ, Category.assoc]
    exact eqToHom_trans_assoc _ _ _
  · exact (h.back _ a).elim
  · rw [h.endo.elim a (𝟙 t)]
    simp

/-- Restriction to the original category and the collapsed object
jointly detect equality of functors, even for the empty initial block. -/
theorem Collapses.hom_ext (c : Collapses β π) (q : Presentation β)
    {F G : WalkingParallelFamily M ⥤ C} (h : π ⋙ F = π ⋙ G) (e : F.obj .zero = G.obj .zero) :
    F = G := by
  have obj (y : WalkingParallelFamily M) : F.obj y = G.obj y := by
    cases y
    · exact e
    · rw [← c.right]
      exact Functor.congr_obj h t
  refine CategoryTheory.Functor.ext obj ?_
  rintro _ _ (y | m)
  · simp
  · obtain ⟨i, b, rfl⟩ := q.onto m
    have ha := congrArg
      (fun a ↦ eqToHom (congrArg F.obj (c.left i)).symm ≫ a ≫ eqToHom (congrArg F.obj c.right))
      (Functor.congr_hom h b)
    simpa only [Functor.comp_map, c.mixed, Functor.map_comp, eqToHom_map, Category.assoc,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] using ha

variable [Subsingleton P] [∀ p : P, Subsingleton (p ⟶ p)]

private theorem point_map {p p' : P} (a : p ⟶ p') :
    a = eqToHom (Subsingleton.elim p p') := by
  obtain rfl := Subsingleton.elim p p'
  exact Subsingleton.elim _ _

/-- Functors out of a strict point are determined by the image of its object. -/
theorem point_ext {F G : P ⥤ C} (p : P) (e : F.obj p = G.obj p) : F = G := by
  have h (y : P) : F.obj y = G.obj y := by rw [Subsingleton.elim y p]; exact e
  refine CategoryTheory.Functor.ext h fun y z a ↦ ?_
  rw [point_map a]
  simp only [eqToHom_map, eqToHom_trans]

/-- The collapse is the strict pushout in `Cat` along any functor into a
one-object category whose only endomorphism is the identity. Fullness of
the initial block forces every internal arrow to map to an identity
after the endpoint identifications. -/
theorem Collapses.isPushout (c : Collapses β π) (h : Block j t) (q : Presentation β)
    [j.Full] (k : A ⥤ P) (p : P) :
    IsPushout j.toCatHom k.toCatHom π.toCatHom
      ((Functor.const P).obj (WalkingParallelFamily.zero : WalkingParallelFamily M)).toCatHom := by
  let z := (Functor.const P).obj (WalkingParallelFamily.zero : WalkingParallelFamily M)
  have w : j.toCatHom ≫ π.toCatHom = k.toCatHom ≫ z.toCatHom := by
    apply Cat.ext
    change j ⋙ π = k ⋙ z
    refine CategoryTheory.Functor.ext c.left ?_
    intro i l a
    change π.map (j.map a) = eqToHom (c.left i) ≫ 𝟙 _ ≫ eqToHom (c.left l).symm
    rw [c.internal, Category.id_comp, eqToHom_trans]
  refine ⟨⟨w⟩, ⟨PushoutCocone.isColimitAux' _ fun s ↦ Classical.choice ?_⟩⟩
  let F := s.inl.toFunctor
  let R := s.inr.toFunctor
  have hw : j ⋙ F = k ⋙ R := congrArg Cat.Hom.toFunctor s.condition
  have e (i : A) : F.obj (j.obj i) = R.obj p :=
    (Functor.congr_obj hw i).trans (congrArg R.obj (Subsingleton.elim (k.obj i) p))
  have he (i l : A) (a : j.obj i ⟶ j.obj l) : F.map a = eqToHom ((e i).trans (e l).symm) := by
    rw [← j.map_preimage a]
    have ha := Functor.congr_hom hw (j.preimage a)
    simp only [Functor.comp_map, Functor.comp_obj, point_map (k.map (j.preimage a)),
      eqToHom_map, eqToHom_trans] at ha
    exact ha
  obtain ⟨G, hG, h0⟩ := c.desc h q F (R.obj p) e he
  refine ⟨⟨G.toCatHom, Cat.ext hG, Cat.ext (point_ext (F := z ⋙ G) (G := R) p h0), ?_⟩⟩
  intro m hl hr
  have hl' : π ⋙ m.toFunctor = F := congrArg Cat.Hom.toFunctor hl
  have hr' : z ⋙ m.toFunctor = R := congrArg Cat.Hom.toFunctor hr
  apply Cat.ext
  exact c.hom_ext q (hl'.trans hG.symm) ((Functor.congr_obj hr' p).trans h0.symm)

/-- The pushout collapsing the initial block has precisely the prescribed
family of parallel arrows. -/
theorem exists_isPushout (h : Block j t) (q : Presentation β) [j.Full] (k : A ⥤ P) (p : P) :
    ∃ π : B ⥤ WalkingParallelFamily M, Collapses β π ∧
      IsPushout j.toCatHom k.toCatHom π.toCatHom
        ((Functor.const P).obj (WalkingParallelFamily.zero : WalkingParallelFamily M)).toCatHom := by
  obtain ⟨π, c⟩ := exists_collapse h q
  exact ⟨π, c, c.isPushout h q k p⟩

end LeanFormalizations.Quasicategories.MixedCategoryPushout
