module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Brown factorization with supplied path-object data

Riehl–Verity, Elements of ∞-Category Theory, Lemma C.1.6, author
pre-publication PDF page 457 (printed page 443). The original category
of fibrant objects has binary products and a terminal object; fibrations
compose, every terminal map is a fibration, fibrations admit pullbacks,
fibrations and trivial fibrations are stable under those pullbacks,
and weak equivalences contain identities and satisfy two-out-of-three.
Only these axioms are needed. The input is an arbitrary chosen path
factorization d followed by e of the diagonal on B.
-/


public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty

noncomputable section

universe u v

namespace LeanFormalizations.RVBrownPath

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]

/-- All arrows are the actual displayed Brown construction: the path
pullback, its second projection, the ordered endpoint pullback, the
strict section, and the resulting classes of the three arrows. -/
structure PathFactorization
    (W F : MorphismProperty C) {A B P : C}
    (f : A ⟶ B) (d : B ⟶ P) (e : P ⟶ B ⨯ B) where
  Q : C
  g : Q ⟶ P
  q : Q ⟶ A
  p : Q ⟶ B
  s : A ⟶ Q
  pathPullback : IsPullback g q (e ≫ prod.fst) f
  projection : p = g ≫ e ≫ prod.snd
  endpointPullback : IsPullback g (prod.lift q p) e (prod.map f (𝟙 B))
  sectionToPath : s ≫ g = f ≫ d
  sectionRetraction : s ≫ q = 𝟙 A
  factorization : s ≫ p = f
  weakSection : W s
  trivialRetraction : (F ⊓ W) q
  fibrationProjection : F p
  weakIffTrivialProjection : W f ↔ (F ⊓ W) p

/-- C.1.6, for arbitrary morphism classes and any supplied diagonal
factorization. In particular no all-pullbacks assumption is introduced:
only pullbacks of arrows in F are requested. -/
def ofPath
    [HasTerminal C]
    (W F : MorphismProperty C)
    [W.ContainsIdentities] [W.HasTwoOutOfThreeProperty]
    [F.IsMultiplicative] [F.IsStableUnderBaseChange]
    [(F ⊓ W).IsStableUnderBaseChange]
    (terminalFibration : ∀ X : C, F (terminal.from X))
    (pullbackFibration :
      ∀ {X Y Z : C} (g : X ⟶ Z) (f : Y ⟶ Z), F g → HasPullback g f)
    {A B P : C} (f : A ⟶ B) (d : B ⟶ P) (e : P ⟶ B ⨯ B)
    (diagonal : d ≫ e = prod.lift (𝟙 B) (𝟙 B))
    (weakDiagonal : W d) (fibrationEndpoints : F e) :
    PathFactorization W F f d e := by
  let a₀ : P ⟶ B := e ≫ prod.fst
  let a₁ : P ⟶ B := e ≫ prod.snd
  have hFfst : F (prod.fst : B ⨯ B ⟶ B) :=
    F.of_isPullback (IsPullback.of_hasBinaryProduct' B B).flip (terminalFibration B)
  have hF0 : F a₀ := F.comp_mem e prod.fst fibrationEndpoints hFfst
  have hd0 : d ≫ a₀ = 𝟙 B := by
    change d ≫ e ≫ prod.fst = 𝟙 B
    rw [← Category.assoc, diagonal, prod.lift_fst]
  have hd1 : d ≫ a₁ = 𝟙 B := by
    change d ≫ e ≫ prod.snd = 𝟙 B
    rw [← Category.assoc, diagonal, prod.lift_snd]
  have hWd0 : W (d ≫ a₀) := by rw [hd0]; exact W.id_mem B
  have hW0 : W a₀ := W.of_precomp d a₀ weakDiagonal hWd0
  let : HasPullback a₀ f := pullbackFibration a₀ f hF0
  let Q := pullback a₀ f
  let g : Q ⟶ P := pullback.fst a₀ f
  let q : Q ⟶ A := pullback.snd a₀ f
  let p : Q ⟶ B := g ≫ a₁
  have hpb : IsPullback g q a₀ f := IsPullback.of_hasPullback a₀ f
  have hq : (F ⊓ W) q :=
    (F ⊓ W).of_isPullback hpb ⟨hF0, hW0⟩
  have hpair : IsPullback g (prod.lift q p) e (prod.map f (𝟙 B)) := by
    apply IsPullback.of_bot _ _ (IsPullback.of_prod_fst_with_id f B).flip
    · simpa only [prod.lift_fst] using hpb
    · apply prod.hom_ext
      · simpa only [Category.assoc, prod.map_fst, prod.lift_fst, prod.lift_fst_assoc, a₀] using hpb.w
      · simp only [Category.assoc, prod.map_snd, prod.lift_snd, Category.comp_id, p, a₁]
  have hFpPair : F (prod.lift q p) := F.of_isPullback hpair fibrationEndpoints
  have hFproj : F (prod.snd : A ⨯ B ⟶ B) :=
    F.of_isPullback (IsPullback.of_hasBinaryProduct' A B) (terminalFibration A)
  have hp : F p := by
    simpa only [prod.lift_snd] using F.comp_mem (prod.lift q p) prod.snd hFpPair hFproj
  have hconstant : (f ≫ d) ≫ a₀ = (𝟙 A) ≫ f := by
    simp only [Category.assoc, hd0, Category.comp_id, Category.id_comp]
  let s : A ⟶ Q := hpb.lift (f ≫ d) (𝟙 A) hconstant
  have hsg : s ≫ g = f ≫ d := hpb.lift_fst _ _ _
  have hsq : s ≫ q = 𝟙 A := hpb.lift_snd _ _ _
  have hsp : s ≫ p = f := by
    change s ≫ g ≫ a₁ = f
    rw [← Category.assoc, hsg, Category.assoc, hd1, Category.comp_id]
  have hWsq : W (s ≫ q) := by rw [hsq]; exact W.id_mem A
  have hWs : W s := W.of_postcomp s q hq.2 hWsq
  have hiff : W f ↔ (F ⊓ W) p := by
    constructor
    · intro hf
      have hWsp : W (s ≫ p) := by rw [hsp]; exact hf
      exact ⟨hp, W.of_precomp s p hWs hWsp⟩
    · intro h
      rw [← hsp]
      exact W.comp_mem s p hWs h.2
  exact
    { Q := Q
      g := g
      q := q
      p := p
      s := s
      pathPullback := hpb
      projection := rfl
      endpointPullback := hpair
      sectionToPath := hsg
      sectionRetraction := hsq
      factorization := hsp
      weakSection := hWs
      trivialRetraction := hq
      fibrationProjection := hp
      weakIffTrivialProjection := hiff }

end LeanFormalizations.RVBrownPath

end

end
