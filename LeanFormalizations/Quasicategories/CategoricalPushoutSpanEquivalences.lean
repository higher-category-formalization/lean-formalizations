module

public import LeanFormalizations.Quasicategories.CategoricalGluing
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import LeanFormalizations.Quasicategories.BoundaryFactorization

/-!
# Invariance of pushouts of attaching spans

A change of one branch is a cobase change along the other attaching
monomorphism. A change of apex first pushes out both branches along
the apex map, giving a cobase change of the original pushout as well.
These computations give the gluing step for the skeletal comparison in
Lurie, HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace SSet

private theorem isPushout_changeLeft {A B B' C : SSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) (b : B ⟶ B') :
    IsPushout b (pushout.inl f g) (pushout.inl (f ≫ b) g)
      (pushout.map f g (f ≫ b) g b (𝟙 C) (𝟙 A) (by simp) (by simp)) := by
  let k := pushout.map f g (f ≫ b) g b (𝟙 C) (𝟙 A) (by simp) (by simp)
  have hs : IsPushout (f ≫ b) g (pushout.inl (f ≫ b) g) (pushout.inr f g ≫ k) := by
    simpa only [k, pushout.inr_desc, Category.id_comp] using IsPushout.of_hasPushout (f ≫ b) g
  apply hs.of_left _ (IsPushout.of_hasPushout f g)
  exact (pushout.inl_desc _ _ _).symm

private theorem isPushout_changeRight {A B C C' : SSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) (c : C ⟶ C') :
    IsPushout c (pushout.inr f g) (pushout.inr f (g ≫ c))
      (pushout.map f g f (g ≫ c) (𝟙 B) c (𝟙 A) (by simp) (by simp)) := by
  let k := pushout.map f g f (g ≫ c) (𝟙 B) c (𝟙 A) (by simp) (by simp)
  have hs : IsPushout (g ≫ c) f (pushout.inr f (g ≫ c)) (pushout.inl f g ≫ k) := by
    simpa only [k, pushout.inl_desc, Category.id_comp] using (IsPushout.of_hasPushout f (g ≫ c)).flip
  apply hs.of_left _ (IsPushout.of_hasPushout f g).flip
  exact (pushout.inr_desc _ _ _).symm

/-- The actual comparison that changes only the left branch by a
categorical equivalence is a categorical equivalence if the right
attaching map is monic. -/
theorem categoricalEquivalences_pushout_changeLeft {A B B' C : SSet.{u}}
    (f : A ⟶ B) (g : A ⟶ C) [Mono g] (b : B ⟶ B')
    (hb : categoricalEquivalences b) :
    categoricalEquivalences
      (pushout.map f g (f ≫ b) g b (𝟙 C) (𝟙 A) (by simp) (by simp)) :=
  by
    let : Mono (pushout.inl f g) :=
      (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout f g) (inferInstance : Mono g)
    exact categoricalEquivalences_of_isPushout_of_mono (isPushout_changeLeft f g b) hb

/-- The actual comparison that changes only the right branch by a
categorical equivalence is a categorical equivalence if the left
attaching map is monic. -/
theorem categoricalEquivalences_pushout_changeRight {A B C C' : SSet.{u}}
    (f : A ⟶ B) [Mono f] (g : A ⟶ C) (c : C ⟶ C')
    (hc : categoricalEquivalences c) :
    categoricalEquivalences
      (pushout.map f g f (g ≫ c) (𝟙 B) c (𝟙 A) (by simp) (by simp)) :=
  by
    let : Mono (pushout.inr f g) :=
      (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout f g).flip (inferInstance : Mono f)
    exact categoricalEquivalences_of_isPushout_of_mono (isPushout_changeRight f g c) hc

private theorem categoricalEquivalences_pushout_map_fixedApex {A B C B' C' : SSet.{u}}
    {f : A ⟶ B} {g : A ⟶ C} [Mono g] {f' : A ⟶ B'} [Mono f'] {g' : A ⟶ C'}
    (b : B ⟶ B') (c : C ⟶ C')
    (eb : f ≫ b = f') (ec : g ≫ c = g')
    (hb : categoricalEquivalences b) (hc : categoricalEquivalences c) :
    categoricalEquivalences
      (pushout.map f g f' g' b c (𝟙 A) (by simpa using eb) (by simpa using ec)) := by
  subst f' g'
  have hl := categoricalEquivalences_pushout_changeLeft f g b hb
  have hr := categoricalEquivalences_pushout_changeRight (f ≫ b) g c hc
  convert categoricalEquivalences.comp_mem _ _ hl hr using 1
  apply pushout.hom_ext <;> simp

private theorem isPushout_spanApex {A A' B C : SSet.{u}} (f : A ⟶ B) (g : A ⟶ C) (a : A ⟶ A') :
    let f₀ := pushout.inr f a
    let g₀ := pushout.inr g a
    IsPushout a (f ≫ pushout.inl f g) (f₀ ≫ pushout.inl f₀ g₀)
      (pushout.map f g f₀ g₀ (pushout.inl f a) (pushout.inl g a) a
        pushout.condition pushout.condition) := by
  intro f₀ g₀
  let j := pushout.map f g f₀ g₀ (pushout.inl f a) (pushout.inl g a) a
    pushout.condition pushout.condition
  have h : a ≫ f₀ ≫ pushout.inl f₀ g₀ = (f ≫ pushout.inl f g) ≫ j := by
    rw [Category.assoc, show (pushout.inl f g) ≫ j =
      (pushout.inl f a) ≫ pushout.inl f₀ g₀ from pushout.inl_desc _ _ _]
    rw [← Category.assoc a, ← pushout.condition, Category.assoc]
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk h
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · let left := pushout.desc (pushout.inl f g ≫ s.inr) s.inl
        (by rw [← Category.assoc, ← s.condition])
    let right := pushout.desc (pushout.inr f g ≫ s.inr) s.inl
        (by rw [← Category.assoc, ← pushout.condition, ← s.condition])
    exact pushout.desc left right (by simp [left, right, f₀, g₀])
  · simp [f₀, g₀]
  · apply pushout.hom_ext <;> simp [j, f₀, g₀]
  · apply pushout.hom_ext
    · apply pushout.hom_ext
      · simpa [j, f₀, g₀, Category.assoc] using
          congrArg ((pushout.inl f g) ≫ ·) hm₂
      · simpa [f₀, g₀, Category.assoc] using hm₁
    · apply pushout.hom_ext
      · simpa [j, f₀, g₀, Category.assoc] using
          congrArg ((pushout.inr f g) ≫ ·) hm₂
      · have eq : g₀ ≫ pushout.inr f₀ g₀ = f₀ ≫ pushout.inl f₀ g₀ := pushout.condition.symm
        calc
          _ = (f₀ ≫ pushout.inl f₀ g₀) ≫ m := by
            change g₀ ≫ pushout.inr f₀ g₀ ≫ m = _
            rw [← Category.assoc, eq]
          _ = s.inl := hm₁
          _ = _ := by simp [f₀, g₀]

/-- A pointwise categorical equivalence of two attaching spans induces a
categorical equivalence on their actual pushouts. Both source attaching maps
and the left target attaching map are monic. -/
theorem categoricalEquivalences_pushout_map_of_mono {A B C A' B' C' : SSet.{u}}
    (f : A ⟶ B) [Mono f] (g : A ⟶ C) [Mono g]
    (f' : A' ⟶ B') [Mono f'] (g' : A' ⟶ C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (eb : f ≫ b = a ≫ f') (ec : g ≫ c = a ≫ g')
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    (hc : categoricalEquivalences c) :
    categoricalEquivalences (pushout.map f g f' g' b c a eb ec) := by
  let f₀ := pushout.inr f a
  let g₀ := pushout.inr g a
  let b₀ := pushout.desc b f' eb
  let c₀ := pushout.desc c g' ec
  let : Mono (pushout.inl f g) :=
    (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout f g) (inferInstance : Mono g)
  let : Mono g₀ :=
    (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout g a).flip (inferInstance : Mono g)
  have ha₀ := categoricalEquivalences_of_isPushout_of_mono (isPushout_spanApex f g a) ha
  have hB := categoricalEquivalences_of_isPushout_of_mono (IsPushout.of_hasPushout f a).flip ha
  have hC := categoricalEquivalences_of_isPushout_of_mono (IsPushout.of_hasPushout g a).flip ha
  have hb₀ : categoricalEquivalences b₀ := by
    apply categoricalEquivalences.of_precomp (pushout.inl f a) _ hB
    simpa [b₀] using hb
  have hc₀ : categoricalEquivalences c₀ := by
    apply categoricalEquivalences.of_precomp (pushout.inl g a) _ hC
    simpa [c₀] using hc
  have hr := categoricalEquivalences_pushout_map_fixedApex b₀ c₀
    (show f₀ ≫ b₀ = f' from pushout.inr_desc _ _ _)
    (show g₀ ≫ c₀ = g' from pushout.inr_desc _ _ _) hb₀ hc₀
  convert categoricalEquivalences.comp_mem _ _ ha₀ hr using 1
  apply pushout.hom_ext <;> simp [b₀, c₀, f₀, g₀]

private theorem categoricalEquivalences_pushout_map_rightFactor {A B C D : SSet.{u}}
    (f : A ⟶ B) [Mono f] (i : A ⟶ C) (p : C ⟶ D) (g : A ⟶ D)
    (e : i ≫ p = g) (hp : categoricalEquivalences p) :
    categoricalEquivalences (pushout.map f i f g (𝟙 B) p (𝟙 A) (by simp) (by simpa using e)) := by
  subst g
  exact categoricalEquivalences_pushout_changeRight f i p hp

/-- A pointwise categorical equivalence of attaching spans induces a categorical
equivalence on their actual pushouts when the left attaching map of each span
is monic. The right attaching maps are arbitrary. -/
theorem categoricalEquivalences_pushout_map_of_mono_left {A B C A' B' C' : SSet.{u}}
    (f : A ⟶ B) [Mono f] (g : A ⟶ C)
    (f' : A' ⟶ B') [Mono f'] (g' : A' ⟶ C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (eb : f ≫ b = a ≫ f') (ec : g ≫ c = a ≫ g')
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    (hc : categoricalEquivalences c) :
    categoricalEquivalences (pushout.map f g f' g' b c a eb ec) := by
  let M := monomorphisms SSet.{u}
  let G := factorizationData M M.rlp g
  let G' := factorizationData M M.rlp g'
  let : Mono G.i := G.hi
  let : Mono G'.i := G'.hi
  have sq : CommSq (a ≫ G'.i) G.i G'.p (G.p ≫ c) := ⟨by
    calc
      (a ≫ G'.i) ≫ G'.p = a ≫ g' := by rw [Category.assoc, G'.fac]
      _ = g ≫ c := ec.symm
      _ = G.i ≫ G.p ≫ c := by rw [← Category.assoc, G.fac]⟩
  have := G'.hp G.i G.hi
  let q := sq.lift
  have hq : categoricalEquivalences q :=
    categoricalEquivalences.of_postcomp q G'.p (categoricalEquivalence_of_rlp_monomorphisms G'.hp)
      (by rw [show q ≫ G'.p = G.p ≫ c from sq.fac_right]
          exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalence_of_rlp_monomorphisms G.hp) hc)
  have mid := categoricalEquivalences_pushout_map_of_mono f G.i f' G'.i a b q eb sq.fac_left ha hb hq
  let lhs := pushout.map f G.i f g (𝟙 B) G.p (𝟙 A) (by simp) (by simp [G.fac])
  let rhs := pushout.map f' G'.i f' g' (𝟙 B') G'.p (𝟙 A') (by simp) (by simp [G'.fac])
  have hl : categoricalEquivalences lhs :=
    categoricalEquivalences_pushout_map_rightFactor f G.i G.p g G.fac
      (categoricalEquivalence_of_rlp_monomorphisms G.hp)
  have hr : categoricalEquivalences rhs :=
    categoricalEquivalences_pushout_map_rightFactor f' G'.i G'.p g' G'.fac
      (categoricalEquivalence_of_rlp_monomorphisms G'.hp)
  apply categoricalEquivalences.of_precomp lhs _ hl
  have compare : lhs ≫ pushout.map f g f' g' b c a eb ec =
      pushout.map f G.i f' G'.i b q a eb sq.fac_left ≫ rhs := by
    apply pushout.hom_ext
    · simp [lhs, rhs]
    · simp [lhs, rhs]
      simpa only [Category.assoc] using congrArg (· ≫ pushout.inr f' g') sq.fac_right.symm
  rw [compare]
  exact categoricalEquivalences.comp_mem _ _ mid hr

end SSet
