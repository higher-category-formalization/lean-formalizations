module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.Cylinder
public import Mathlib.AlgebraicTopology.ModelCategory.Instances

/-!
# Relative interval replacement over a base

The [object step in HTT A.3.2.24](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3601-L3628)
changes the labels on adjoined points, not the given functor on the old source.
An interval whose inversion pushout is a weak equivalence realizes a specified
vertical arrow. Gluing any family of the intervals to the unchanged old source
allows a prescribed extension to be replaced over its *original* base map.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe w v u

namespace LeanFormalizations.RelativeInterval

variable {M : Type u} [Category.{v} M] [ModelCategory M]
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Realize the whole specified edge over a constant lower interval. The weak equivalence
assumption is on the derived-inversion pushout leg, not an assumption that a lift exists. -/
def realize {W E Q X D : M} (j : W ⟶ E) [Cofibration j] (r : E ⟶ Q)
    (p : X ⟶ D) [Fibration p] (edge : W ⟶ X) (d : Q ⟶ D)
    (w : edge ≫ p = j ≫ r ≫ d) [WeakEquivalence (pushout.inl edge j)] :
    { h : E ⟶ X // j ≫ h = edge ∧ h ≫ p = r ≫ d } := by
  let base := pushout.desc p (r ≫ d) w
  let sq : CommSq (𝟙 X) (pushout.inl edge j) p base := ⟨by simp [base]⟩
  refine ⟨pushout.inr edge j ≫ sq.lift, ?_, ?_⟩
  · rw [← Category.assoc, ← pushout.condition, Category.assoc, sq.fac_left, Category.comp_id]
  · rw [Category.assoc, sq.fac_right, pushout.inr_desc]

/-- A cylinder of `B` under `A`, with a homotopy over `d`. Its relative fold starts at
`B ⨿_A B`, not `B ⨿ B`. Neither endpoint need be changed on `A`. -/
structure RelativeHomotopy {A B X D : M} (l : A ⟶ B) (p : X ⟶ D) (d : B ⟶ D) (f g : B ⟶ X) where
  I : M
  first : B ⟶ I
  last : B ⟶ I
  π : I ⟶ B
  first_π : first ≫ π = 𝟙 B
  last_π : last ≫ π = 𝟙 B
  fixed : l ≫ first = l ≫ last
  cof_boundary : Cofibration (pushout.desc first last fixed)
  weak_π : WeakEquivalence π
  homotopy : I ⟶ X
  first_h : first ≫ homotopy = f
  last_h : last ≫ homotopy = g
  over : homotopy ≫ p = π ≫ d

/-- Replace a weak cylinder witness by a relative cylinder with cofibrational boundary.
Factoring the map *from the relative boundary* leaves both old endpoint values intact. -/
private def good {A B X D R : M} {l : A ⟶ B} {p : X ⟶ D} {d : B ⟶ D}
    (a b : B ⟶ R) (h : l ≫ a = l ≫ b) (r : R ⟶ B) [WeakEquivalence r]
    (ha : a ≫ r = 𝟙 B) (hb : b ≫ r = 𝟙 B) (H : R ⟶ X) (hH : H ≫ p = r ≫ d) :
    RelativeHomotopy l p d (a ≫ H) (b ≫ H) := by
  let e := factorizationData (cofibrations M) (trivialFibrations M) (pushout.desc a b h)
  have he : Cofibration e.i := (cofibration_iff _).2 e.hi
  have hp : WeakEquivalence e.p := (weakEquivalence_iff _).2 e.hp.2
  let a' := pushout.inl l l ≫ e.i
  let b' := pushout.inr l l ≫ e.i
  have e₁ : a' ≫ e.p = a := by simp [a', Category.assoc, e.fac]
  have e₂ : b' ≫ e.p = b := by simp [b', Category.assoc, e.fac]
  have hf : l ≫ a' = l ≫ b' := by simp only [a', b', ← Category.assoc, pushout.condition]
  have hd : pushout.desc a' b' hf = e.i := by apply pushout.hom_ext <;> simp [a', b']
  exact { I := e.Z, first := a', last := b', π := e.p ≫ r
          first_π := by rw [← Category.assoc, e₁, ha]
          last_π := by rw [← Category.assoc, e₂, hb]
          fixed := hf, cof_boundary := hd ▸ he, weak_π := inferInstance
          homotopy := e.p ≫ H
          first_h := by rw [← Category.assoc, e₁]
          last_h := by rw [← Category.assoc, e₂]
          over := by rw [Category.assoc, hH, Category.assoc] }

/-- Extend a change of boundary along `k`, under `l` and over `d`. A trivial-cofibrational
starting endpoint is sufficient. No localization equation or relative cylinder on `B` is supplied. -/
theorem rectify {A S B X D : M} (l : A ⟶ S) (k : S ⟶ B) [Cofibration k]
    (T : Precylinder S) [Cofibration T.i₁] [WeakEquivalence T.i₁] (fixed : l ≫ T.i₁ = l ≫ T.i₀)
    (p : X ⟶ D) [Fibration p] (d : B ⟶ D) (g : B ⟶ X) (wg : g ≫ p = d)
    (H : T.I ⟶ X) (start : T.i₁ ≫ H = k ≫ g) (hH : H ≫ p = T.π ≫ k ≫ d) :
    ∃ g' : B ⟶ X, k ≫ g' = T.i₀ ≫ H ∧ g' ≫ p = d ∧ Nonempty (RelativeHomotopy (l ≫ k) p d g g') := by
  let V := pushout T.i₁ k
  let m : V ⟶ B := pushout.desc (T.π ≫ k) (𝟙 B) (by simp)
  let vH : V ⟶ X := pushout.desc H g start
  have fold : pushout.inr T.i₁ k ≫ m = 𝟙 B := pushout.inr_desc ..
  have hm : WeakEquivalence m := weakEquivalence_of_precomp_of_fac fold
  let e := factorizationData (trivialCofibrations M) (fibrations M) m
  have : Cofibration e.i := (cofibration_iff _).2 e.hi.1
  have : WeakEquivalence e.i := (weakEquivalence_iff _).2 e.hi.2
  have : Fibration e.p := (fibration_iff _).2 e.hp
  have : WeakEquivalence e.p := weakEquivalence_of_precomp_of_fac e.fac
  let a := pushout.inr T.i₁ k ≫ e.i
  let n := T.i₀ ≫ pushout.inl T.i₁ k ≫ e.i
  have ha : a ≫ e.p = 𝟙 B := by simp [a, e.fac, m]
  have hn : n ≫ e.p = k := by simp [n, e.fac, m]
  let newSq : CommSq n k e.p (𝟙 B) := ⟨by rw [hn, Category.comp_id]⟩
  let b := newSq.lift
  have hb : b ≫ e.p = 𝟙 B := newSq.fac_right
  have hkb : k ≫ b = n := newSq.fac_left
  have rel : (l ≫ k) ≫ a = (l ≫ k) ≫ b := by
    simp only [a, Category.assoc, hkb, n]
    rw [← pushout.condition_assoc, ← Category.assoc l, fixed, Category.assoc]
  have compat : vH ≫ p = m ≫ d := by
    apply pushout.hom_ext
    · simpa [vH, m] using hH
    · simpa [vH, m] using wg
  let liftSq : CommSq vH e.i p (e.p ≫ d) := ⟨by rw [compat, ← Category.assoc, e.fac]⟩
  let K := liftSq.lift
  have hK : e.i ≫ K = vH := liftSq.fac_left
  have hD : K ≫ p = e.p ≫ d := liftSq.fac_right
  have old : a ≫ K = g := by simp [a, hK, vH]
  refine ⟨b ≫ K, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hkb]; simp [n, hK, vH]
  · rw [Category.assoc, hD, ← Category.assoc, hb, Category.id_comp]
  · rw [← old]; exact ⟨good a b rel e.p ha hb K hD⟩

section Family

variable {J : Type w} [HasCoproductsOfShape J M]

/-- Keep the entire old summand and adjoin the indicated family. -/
abbrev adjoin (A : M) (Q : J → M) := A ⨿ ∐ Q

/-- The original inclusion of the `i`th new summand. -/
abbrev slot (A : M) (Q : J → M) (i : J) : Q i ⟶ adjoin A Q := Sigma.ι Q i ≫ coprod.inr

/-- Apply the family of maps and leave `A` fixed. -/
abbrev onNew (A : M) {Q E : J → M} (f : ∀ i, Q i ⟶ E i) : adjoin A Q ⟶ adjoin A E :=
  coprod.map (𝟙 A) (Limits.Sigma.map f)

@[reassoc (attr := simp)] theorem slot_onNew (A : M) {Q E : J → M} (f : ∀ i, Q i ⟶ E i) (i : J) :
    slot A Q i ≫ onNew A f = f i ≫ slot A E i := by simp [slot, onNew]

/-- Equality on the old summand and all the specified new ones detects equality of maps out. -/
theorem adjoin_ext {A X : M} {Q : J → M} {f g : adjoin A Q ⟶ X}
    (ha : coprod.inl ≫ f = coprod.inl ≫ g) (hq : ∀ i, slot A Q i ≫ f = slot A Q i ≫ g) : f = g := by
  apply coprod.hom_ext ha
  apply Sigma.hom_ext; intro i; simpa [slot] using hq i

/-- Coproduct intervals for just the new summands, with the old one left unchanged. -/
def familyCylinder (A : M) {Q : J → M} (T : ∀ i, Precylinder (Q i)) : Precylinder (adjoin A Q) where
  I := adjoin A (fun i ↦ (T i).I)
  i₀ := onNew A fun i ↦ (T i).i₀
  i₁ := onNew A fun i ↦ (T i).i₁
  π := onNew A fun i ↦ (T i).π
  i₀_π := by
    apply adjoin_ext
    · simp [onNew]
    · intro i; simp [slot, onNew]
  i₁_π := by
    apply adjoin_ext
    · simp [onNew]
    · intro i; simp [slot, onNew]

private theorem weak_onNew (A : M) {Q E : J → M} (f : ∀ i, Q i ⟶ E i)
    [∀ i, Cofibration (f i)] [∀ i, WeakEquivalence (f i)] : WeakEquivalence (onNew A f) := by
  have ht : trivialCofibrations M (coprod.map (𝟙 A) (Limits.Sigma.map f)) := by
    apply MorphismProperty.colimMap
    rintro (_ | _)
    · exact mem_trivialCofibrations (𝟙 A)
    · exact mem_trivialCofibrations (Limits.Sigma.map f)
  exact (weakEquivalence_iff _).2 ht.2

/-- Rectify all adjoined labels at once. `H i` goes from the desired new value to
that of `g`, and lies over the prescribed base label composed with the collapse. -/
theorem rectifyFamily {A B X D : M} {Q : J → M} (T : ∀ i, Precylinder (Q i))
    [∀ i, Cofibration (T i).i₁] [∀ i, WeakEquivalence (T i).i₁]
    (k : adjoin A Q ⟶ B) [Cofibration k] (p : X ⟶ D) [Fibration p] (d : B ⟶ D)
    (g : B ⟶ X) (wg : g ≫ p = d) (H : ∀ i, (T i).I ⟶ X)
    (start : ∀ i, (T i).i₁ ≫ H i = slot A Q i ≫ k ≫ g)
    (base : ∀ i, H i ≫ p = (T i).π ≫ slot A Q i ≫ k ≫ d) :
    ∃ g' : B ⟶ X, (coprod.inl : A ⟶ adjoin A Q) ≫ k ≫ g' = coprod.inl ≫ k ≫ g ∧
      (∀ i, slot A Q i ≫ k ≫ g' = (T i).i₀ ≫ H i) ∧ g' ≫ p = d ∧
      Nonempty (RelativeHomotopy (coprod.inl ≫ k) p d g g') := by
  let C := familyCylinder A T
  let old := (coprod.inl : A ⟶ adjoin A Q)
  let F : C.I ⟶ X := coprod.desc (old ≫ k ≫ g) (Sigma.desc H)
  have cf : Cofibration C.i₁ := inferInstanceAs (Cofibration (onNew A fun i ↦ (T i).i₁))
  have wf : WeakEquivalence C.i₁ := weak_onNew A fun i ↦ (T i).i₁
  have leg₀ : old ≫ C.i₀ = coprod.inl := by simp [C, familyCylinder, old, onNew]
  have leg₁ : old ≫ C.i₁ = coprod.inl := by simp [C, familyCylinder, old, onNew]
  have hstart : C.i₁ ≫ F = k ≫ g := by
    apply adjoin_ext
    · rw [← Category.assoc, leg₁]; exact coprod.inl_desc ..
    · intro i
      change slot A Q i ≫ onNew A (fun i ↦ (T i).i₁) ≫ F = _
      simpa [slot, onNew, F] using start i
  have hbase : F ≫ p = C.π ≫ k ≫ d := by
    apply adjoin_ext
    · simp [F, C, familyCylinder, onNew, old, wg]
    · intro i
      change slot A _ i ≫ F ≫ p = slot A _ i ≫ onNew A (fun i ↦ (T i).π) ≫ k ≫ d
      simpa [F, slot, onNew] using base i
  obtain ⟨g', new, over, cyl⟩ := rectify old k C (leg₁.trans leg₀.symm) p d g wg F hstart hbase
  refine ⟨g', ?_, ?_, over, cyl⟩
  · rw [new, ← Category.assoc, leg₀]; exact coprod.inl_desc ..
  · intro i
    rw [new]; change slot A Q i ≫ onNew A (fun i ↦ (T i).i₀) ≫ F = _
    simp [F, slot, onNew]

end Family

section Factorization

/-- Objects under the old source and over the prescribed base, for a fixed composite `s`. -/
abbrev Factors {A D : M} (s : A ⟶ D) := Under (Over.mk s)

private def factorObj {A D B : M} {s : A ⟶ D} (l : A ⟶ B) (d : B ⟶ D) (w : l ≫ d = s) : Factors s :=
  Under.mk (Over.homMk (U := Over.mk s) (V := Over.mk d) l w)

private def factorMap {A D : M} {s : A ⟶ D} {U V : Factors s} (f : U.right.left ⟶ V.right.left)
    (under : U.hom.left ≫ f = V.hom.left) (over : f ≫ V.right.hom = U.right.hom) : U ⟶ V :=
  Under.homMk (Over.homMk f over) (Over.OverMorphism.ext under)

omit [ModelCategory M] in
private theorem factor_ext {A D : M} {s : A ⟶ D} {U V : Factors s} {f g : U ⟶ V}
    (w : f.right.left = g.right.left) : f = g := Under.UnderMorphism.ext (Over.OverMorphism.ext w)

/-- The two actual arrows agree after any functor out of the under–over category that
inverts underlying weak equivalences. No equality in a localization is an input. -/
theorem RelativeHomotopy.map_eq {A D : M} {s : A ⟶ D} {U V : Factors s} {f g : U ⟶ V}
    (H : RelativeHomotopy U.hom.left V.right.hom U.right.hom f.right.left g.right.left)
    {N : Type*} [Category* N] (L : Factors s ⥤ N)
    (inverts : ∀ {Y Z : Factors s} (r : Y ⟶ Z), WeakEquivalence r.right.left → IsIso (L.map r)) :
    L.map f = L.map g := by
  have h : U.hom.left ≫ U.right.hom = s := Over.w U.hom
  let I : Factors s := factorObj (U.hom.left ≫ H.first) (H.π ≫ U.right.hom)
    (by rw [Category.assoc, ← Category.assoc H.first, H.first_π, Category.id_comp, h])
  let r : I ⟶ U := factorMap H.π (by change (U.hom.left ≫ H.first) ≫ H.π = _; simp [H.first_π]) rfl
  let i₀ : U ⟶ I := factorMap H.first rfl (by
    change H.first ≫ H.π ≫ _ = _; rw [← Category.assoc, H.first_π, Category.id_comp])
  let i₁ : U ⟶ I := factorMap H.last H.fixed.symm (by
    change H.last ≫ H.π ≫ _ = _; rw [← Category.assoc, H.last_π, Category.id_comp])
  let K : I ⟶ V := factorMap H.homotopy (by
    change (U.hom.left ≫ H.first) ≫ H.homotopy = V.hom.left
    rw [Category.assoc, H.first_h]; exact congrArg (·.left) (Under.w f)) H.over
  let := inverts r H.weak_π
  have eq : L.map i₀ = L.map i₁ := by
    apply (cancel_mono (L.map r)).1
    rw [← L.map_comp, ← L.map_comp]; exact congrArg L.map (factor_ext (H.first_π.trans H.last_π.symm))
  rw [← (factor_ext H.first_h : i₀ ≫ K = f), ← (factor_ext H.last_h : i₁ ≫ K = g), L.map_comp, L.map_comp, eq]

end Factorization

end
end LeanFormalizations.RelativeInterval
