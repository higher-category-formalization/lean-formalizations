module

public import LeanFormalizations.Quasicategories.InnerAnodyneRestriction
public import LeanFormalizations.Quasicategories.Isofibrations
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

import LeanFormalizations.Quasicategories.InnerAnodyneVertices

/-!
# The categorical-equivalence test

Test a simplicial map by precomposition into each quasicategory in the same
universe and then by isomorphism classes in the resulting homotopy categories.
The inner-anodyne implication is used in the categorical-equivalence comparison
in Cisinski's *Higher Categories and Homotopical Algebra*, Ch. 3.
-/

public section

open CategoryTheory CategoryTheory.MorphismProperty CategoryTheory.Limits
open MonoidalCategory MonoidalClosed Opposite
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace SSet

/-- A map passes the categorical-equivalence test if restriction into each
quasicategory induces a bijection on isomorphism classes in the homotopy category. -/
@[expose]
def categoricalEquivalences : MorphismProperty SSet.{u} :=
  fun _ _ f ↦ ∀ (Q : SSet.{u}) [Quasicategory Q],
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q))

private abbrev categoricalEquivalenceTest (Q : SSet.{u}) : MorphismProperty SSet.{u} :=
  ((isomorphisms (Type u)).inverseImage
    (MonoidalClosed.internalHom ⋙ (evaluation SSet SSet).obj Q ⋙
      hoFunctor ⋙ isomorphismClasses)).unop

private theorem categoricalEquivalenceTest_iff {A B : SSet.{u}} (f : A ⟶ B) (Q : SSet.{u}) :
    categoricalEquivalenceTest Q f ↔
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((MonoidalClosed.pre f).app Q)) :=
  CategoryTheory.isIso_iff_bijective _

instance : categoricalEquivalences.{u}.IsMultiplicative where
  id_mem A Q _ := (categoricalEquivalenceTest_iff (𝟙 A) Q).1 ((categoricalEquivalenceTest Q).id_mem A)
  comp_mem f g hf hg Q _ :=
    (categoricalEquivalenceTest_iff (f ≫ g) Q).1 <|
      (categoricalEquivalenceTest Q).comp_mem f g
        ((categoricalEquivalenceTest_iff f Q).2 (hf Q))
        ((categoricalEquivalenceTest_iff g Q).2 (hg Q))

instance : categoricalEquivalences.{u}.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg Q _ :=
    (categoricalEquivalenceTest_iff f Q).1 <|
      (categoricalEquivalenceTest Q).of_postcomp f g
        ((categoricalEquivalenceTest_iff g Q).2 (hg Q))
        ((categoricalEquivalenceTest_iff (f ≫ g) Q).2 (hfg Q))
  of_precomp f g hf hfg Q _ :=
    (categoricalEquivalenceTest_iff g Q).1 <|
      (categoricalEquivalenceTest Q).of_precomp f g
        ((categoricalEquivalenceTest_iff f Q).2 (hf Q))
        ((categoricalEquivalenceTest_iff (f ≫ g) Q).2 (hfg Q))

instance : categoricalEquivalences.{u}.IsStableUnderRetracts where
  of_retract {_ _ _ _ f g} h hg Q _ :=
    (categoricalEquivalenceTest_iff f Q).1 <|
      (categoricalEquivalenceTest Q).of_retract h ((categoricalEquivalenceTest_iff g Q).2 (hg Q))

private theorem map_pre_eq_of_coherentHomotopy {A B : SSet.{u}} {f g : A ⟶ B}
    (H : A ⊗ coherentIso.{u} ⟶ B)
    (h₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = f)
    (h₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = g) (Q : SSet.{u}) :
    (hoFunctor ⋙ isomorphismClasses).map ((pre f).app Q) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre g).app Q) := by
  apply ConcreteCategory.hom_ext
  intro t
  refine Quotient.inductionOn t ?_
  intro a
  induction a using HomotopyCategory.rec with
  | mk z =>
    -- A vertex of the internal hom determines a map out of `B` using the terminal simplex.
    let w := SSet.yonedaEquiv.symm z
    let toPoint := SSet.stdSimplex.isTerminalObj₀.from B
    let pointSection := lift (𝟙 B) toPoint
    let homotopy : coherentIso ⟶ (ihom A).obj Q := curry (H ≫ pointSection ≫ uncurry w)
    have atVertex (v : coherentIso _⦋0⦌) (k : A ⟶ B)
        (hk : lift (𝟙 A) (SSet.const v) ≫ H = k) :
        homotopy.app _ v = ((pre k).app Q).app _ z := by
      have hleft : A ◁ SSet.yonedaEquiv.symm v =
          fst A Δ[0] ≫ lift (𝟙 A) (SSet.const v) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [SSet.yonedaEquiv_symm_zero]
      have hright : fst A Δ[0] ≫ k ≫ pointSection = k ▷ Δ[0] := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [pointSection]
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      have h : SSet.yonedaEquiv.symm v ≫ homotopy = w ≫ (pre k).app Q := by
        apply uncurry_injective
        dsimp only [homotopy]
        rw [uncurry_natural_left, uncurry_curry, uncurry_pre_app, hleft, Category.assoc,
          reassoc_of% hk, ← reassoc_of% hright]
      have hv := congrArg (fun r ↦ SSet.yonedaEquiv r) h
      simpa only [w, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using hv
    apply Quotient.sound
    change IsIsomorphic (HomotopyCategory.mk (((pre f).app Q).app _ z))
      (HomotopyCategory.mk (((pre g).app Q).app _ z))
    rw [← atVertex coherentIso.x₀ f h₀, ← atVertex coherentIso.x₁ g h₁]
    let e := coherentIso.invStructHom.map homotopy
    refine ⟨⟨HomotopyCategory.homMk (coherentIso.hom.map homotopy),
      HomotopyCategory.homMk e.inv, ?_, ?_⟩⟩
    · simpa using HomotopyCategory.homMk_comp_homMk e.homInvId
    · simpa using HomotopyCategory.homMk_comp_homMk e.invHomId

/-- A coherent deformation retraction gives two maps passing the
categorical-equivalence test. The strict section identity supplies one composite,
and the homotopy along the walking coherent isomorphism supplies the other.
See Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.1.23. -/
theorem categoricalEquivalences_of_coherentDeformationRetraction {A B : SSet.{u}}
    {p : A ⟶ B} {s : B ⟶ A} (hs : s ≫ p = 𝟙 B)
    (H : A ⊗ coherentIso.{u} ⟶ A)
    (h₀ : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ H = p ≫ s)
    (h₁ : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ H = 𝟙 A) :
    categoricalEquivalences p ∧ categoricalEquivalences s := by
  have hp : categoricalEquivalences p := by
    intro Q _
    let F := hoFunctor ⋙ isomorphismClasses
    let fp := (pre p).app Q
    let fs := (pre s).app Q
    have hleft : fp ≫ fs = 𝟙 _ := by
      change ((pre p) ≫ (pre s)).app Q = _
      rw [← pre_map, hs, pre_id]
      rfl
    have hright : F.map (fs ≫ fp) = 𝟙 _ := by
      change F.map ((pre s ≫ pre p).app Q) = _
      rw [← pre_map, map_pre_eq_of_coherentHomotopy H h₀ h₁ Q, pre_id]
      exact F.map_id _
    have hleft' : F.map fp ≫ F.map fs = 𝟙 _ := by
      rw [← F.map_comp, hleft, F.map_id]
    have L : Function.LeftInverse (F.map fs) (F.map fp) := fun x ↦
      ConcreteCategory.congr_hom hleft' x
    have R : Function.RightInverse (F.map fs) (F.map fp) := fun x ↦
      ConcreteCategory.congr_hom ((F.map_comp fs fp).symm.trans hright) x
    exact ⟨L.injective, R.surjective⟩
  refine ⟨hp, categoricalEquivalences.of_postcomp s p hp ?_⟩
  rw [hs]
  exact categoricalEquivalences.id_mem _

/-- A simplicial map lifting against all monomorphisms passes the categorical-equivalence test. -/
theorem categoricalEquivalence_of_rlp_monomorphisms {A B : SSet.{u}} {p : A ⟶ B}
    (hp : (monomorphisms SSet.{u}).rlp p) : categoricalEquivalences p := by
  obtain ⟨s, H, hs, h₀, h₁, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  exact (categoricalEquivalences_of_coherentDeformationRetraction hs H h₀ h₁).1

example : ∃ s : (⊤_ SSet.{u}) ⟶ coherentIso.{u},
    categoricalEquivalences (terminal.from coherentIso.{u}) ∧ categoricalEquivalences s := by
  obtain ⟨s, H, hs, h₀, h₁, _⟩ :=
    exists_coherentSection_of_rlp_monomorphisms coherentIso.rlp_terminal_from
  exact ⟨s, categoricalEquivalences_of_coherentDeformationRetraction hs H h₀ h₁⟩

/-- Inner anodyne extensions pass the categorical-equivalence test. -/
theorem innerAnodyneExtensions.categoricalEquivalence {A B : SSet.{u}} {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) : categoricalEquivalences i := by
  intro Q _
  exact bijective_hoIsoClasses_of_rlp_monomorphisms (hi.rlp_pre (Q := Q))

example : categoricalEquivalences (horn.{u} 2 1).ι :=
  (innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide) (by decide)).categoricalEquivalence

/-- The source inclusion of the coherent interval passes the categorical-equivalence test. -/
theorem coherentIso.categoricalEquivalence_sourceInclusion :
    categoricalEquivalences coherentIso.sourceInclusion.{u} := by
  let p := terminal.from coherentIso.{u}
  refine categoricalEquivalences.of_postcomp _ p
    (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from) ?_
  have : IsIso (coherentIso.sourceInclusion.{u} ≫ p) :=
    isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
  exact categoricalEquivalences.of_isIso _

/-- The interval source inclusion cannot be inner anodyne because a point cannot cover both vertices. -/
theorem coherentIso.not_innerAnodyne_sourceInclusion :
    ¬ innerAnodyneExtensions coherentIso.sourceInclusion.{u} := by
  intro h
  obtain ⟨x, hx⟩ := h.bijective_app_zero.2 coherentIso.x₀
  obtain ⟨y, hy⟩ := h.bijective_app_zero.2 coherentIso.x₁
  have he : x = y := by
    apply SSet.yonedaEquiv.symm.injective
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [he] at hx
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) (hx.symm.trans hy))

/-- The simplicial monomorphisms that pass the categorical-equivalence test. -/
@[expose]
def categoricalAnodyneExtensions : MorphismProperty SSet.{u} :=
  monomorphisms _ ⊓ categoricalEquivalences

/-- A categorical fibration lifts on the right against the categorical anodyne extensions. -/
abbrev categoricalFibrations : MorphismProperty SSet.{u} := categoricalAnodyneExtensions.rlp

private theorem coherentSource_categoricalAnodyne :
    categoricalAnodyneExtensions coherentIso.sourceInclusion.{u} :=
  ⟨SSet.stdSimplex.isTerminalObj₀.mono_from _, coherentIso.categoricalEquivalence_sourceInclusion⟩

/-- A categorical fibration satisfies both the inner horn and coherent-source lifting tests. -/
theorem categoricalFibrations_le_quasicategoryIsofibrations :
    categoricalFibrations.{u} ≤ quasicategoryIsofibrations := by
  intro X Y p hp
  refine (quasicategoryIsofibrations_iff p).2 ⟨⟨?_⟩, hp _ coherentSource_categoricalAnodyne⟩
  intro A B i hi
  have hinner : innerAnodyneExtensions i := by
    rw [innerAnodyneExtensions_eq_llp_rlp]
    exact le_llp_rlp _ _ hi
  exact hp _ ⟨innerHornInclusions_le_monomorphisms i hi, hinner.categoricalEquivalence⟩

example : categoricalFibrations (terminal.from coherentIso.{u}) :=
  antitone_rlp inf_le_left _ coherentIso.rlp_terminal_from

end SSet
