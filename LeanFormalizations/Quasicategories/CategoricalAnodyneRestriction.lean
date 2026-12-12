module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences

import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Restriction along categorical anodyne extensions

An extension into a quasicategory can first be found on the vertices of
the equivalence cores of the two function spaces. Stability of categorical
anodyne extensions under pushout-product with any monomorphism then gives
all-monomorphism lifting for the entire restriction map.

We use the Leibniz adjunction of Riehl–Verity, *Elements of ∞-Category
Theory*, C.2.8–11. The pullback-hom statement here uses categorical
fibrations and categorical anodyne extensions as defined by the simplicial
categorical-equivalence test. Compare D.5.2(iii–iv) and E.2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- A map into a quasicategory extends along every monomorphism that
is a categorical equivalence. -/
theorem extends_of_mono_categoricalEquivalence {A B Q : SSet.{u}} [Q.Quasicategory]
    (i : A ⟶ B) [Mono i] (hi : categoricalEquivalences i) (a : A ⟶ Q) :
    ∃ b : B ⟶ Q, i ≫ b = a := by
  let p := (pre i).app Q
  have hp := rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
    (quasicategoryIsofibrations_pre_of_mono i Q) ((categoricalEquivalences_iff_pre i).1 hi Q)
  obtain ⟨sec, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  let T := (Δ[0] : SSet.{u})
  let : T.KanComplex := kanComplex_standardPoint
  let E := equivalenceCoreLiftEquiv T ((ihom A).obj Q)
  let l := E.symm (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A Q a))
  let v := l ≫ sec ≫ (equivalenceCore ((ihom B).obj Q)).ι
  let b := (functionSpaceVertexEquiv B Q).symm (SSet.yonedaEquiv v)
  refine ⟨b, (functionSpaceVertexEquiv A Q).injective ?_⟩
  rw [← functionSpaceVertexEquiv_pre, show functionSpaceVertexEquiv B Q b = SSet.yonedaEquiv v
    from (functionSpaceVertexEquiv B Q).apply_symm_apply _]
  have h : v ≫ p = SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A Q a) := by
    simp only [v, Category.assoc, ← equivalenceCoreMap_ι]
    rw [reassoc_of% hs]
    exact E.apply_symm_apply _
  calc
    _ = SSet.yonedaEquiv (v ≫ p) := (SSet.yonedaEquiv_comp _ _).symm
    _ = _ := by rw [h, Equiv.apply_symm_apply]

end LeanFormalizations.Quasicategories

namespace SSet

/-- Quasicategories are precisely the objects whose terminal projections
lift against all categorical anodyne extensions. -/
theorem quasicategory_iff_categoricalFibrations_terminal_from (Q : SSet.{u}) :
    Q.Quasicategory ↔ categoricalFibrations (terminal.from Q) := by
  constructor
  · intro hQ A B i hi
    let : Mono i := hi.1
    constructor
    intro a b _
    obtain ⟨l, hl⟩ := LeanFormalizations.Quasicategories.extends_of_mono_categoricalEquivalence
      i hi.2 a
    exact CommSq.HasLift.mk' ⟨l, hl, terminal.hom_ext _ _⟩
  · intro hp
    exact (quasicategory_iff_innerFibration Q).2 ((quasicategoryIsofibrations_iff _).1
      (categoricalFibrations_le_quasicategoryIsofibrations _ hp)).1

/-- The pushout-product of two monomorphisms is categorical anodyne
whenever either factor is a categorical equivalence. -/
theorem categoricalAnodyneExtensions_pushoutObjObjι {A B K L : SSet.{u}}
    {i : A ⟶ B} {j : K ⟶ L} [Mono i] [Mono j]
    (sq : (curriedTensor SSet).PushoutObjObj i j)
    (h : categoricalEquivalences i ∨ categoricalEquivalences j) :
    categoricalAnodyneExtensions sq.ι := by
  refine ⟨mono_pushoutProduct sq, ?_⟩
  rcases h with hi | hj
  · have hk : categoricalAnodyneExtensions (i ▷ K) :=
      ⟨inferInstanceAs (Mono ((tensorRight K).map i)), hi.whiskerRight K⟩
    have hr := categoricalAnodyneExtensions_of_isPushout sq.isPushout hk
    apply categoricalEquivalences.of_precomp sq.inr _ hr.2
    rw [sq.inr_ι]
    exact hi.whiskerRight L
  · have ha : categoricalAnodyneExtensions (A ◁ j) :=
      ⟨inferInstanceAs (Mono ((tensorLeft A).map j)), hj.whiskerLeft A⟩
    have hl := categoricalAnodyneExtensions_of_isPushout sq.isPushout.flip ha
    apply categoricalEquivalences.of_precomp sq.inl _ hl.2
    rw [sq.inl_ι]
    exact hj.whiskerLeft B

/-- The Leibniz cotensor of a categorical fibration with a categorical
anodyne extension lifts against every simplicial monomorphism. -/
theorem categoricalAnodyneExtensions.rlp_pullbackObjObjπ
    {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y}
    (hi : categoricalAnodyneExtensions i) (hp : categoricalFibrations p)
    (sq : internalHom.PullbackObjObj i p) :
    (monomorphisms SSet).rlp sq.π := by
  intro K L j hj
  let : Mono i := hi.1
  let : Mono j := hj
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod sq]
  exact hp prod.ι (categoricalAnodyneExtensions_pushoutObjObjι prod (.inl hi.2))

/-- Restriction into a quasicategory along a categorical anodyne extension
lifts against all simplicial monomorphisms. -/
theorem categoricalAnodyneExtensions.rlp_pre
    {A B Q : SSet.{u}} {i : A ⟶ B} [Q.Quasicategory] (hi : categoricalAnodyneExtensions i) :
    (monomorphisms SSet).rlp ((pre i).app Q) :=
  hi.rlp_pullbackObjObjπ ((quasicategory_iff_categoricalFibrations_terminal_from Q).1 inferInstance)
    (Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from Q) terminalIsTerminal)

/-- A simplicial monomorphism is a categorical equivalence exactly when
restriction into each quasicategory lifts against all monomorphisms. -/
theorem categoricalEquivalences_iff_rlp_monomorphisms_pre
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    categoricalEquivalences i ↔ ∀ (Q : SSet.{u}) [Q.Quasicategory],
      (monomorphisms SSet).rlp ((pre i).app Q) := by
  constructor
  · intro hi Q hQ
    exact (show categoricalAnodyneExtensions i from ⟨inferInstance, hi⟩).rlp_pre
  · intro h Q hQ
    exact bijective_hoIsoClasses_of_rlp_monomorphisms (h Q)

-- The source inclusion is not inner anodyne and the walking arrow is
-- not Kan. Restriction still lifts the boundary of a triangle.
example :
    let i := coherentIso.sourceInclusion.{0}
    let Q := nerve (Fin 2)
    ¬ innerAnodyneExtensions i ∧ ¬ Q.KanComplex ∧
      HasLiftingProperty (boundary 2).ι ((pre i).app Q) := by
  intro i Q
  have hi : categoricalAnodyneExtensions i :=
    ⟨stdSimplex.isTerminalObj₀.mono_from _, coherentIso.categoricalEquivalence_sourceInclusion⟩
  refine ⟨coherentIso.not_innerAnodyne_sourceInclusion, ?_, hi.rlp_pre _ inferInstance⟩
  intro h
  let e := nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  have hm : e.edge ∈ (equivalenceCore Q).obj (Opposite.op ⦋1⦌) :=
    range_le_equivalenceCore_of_kanComplex (𝟙 Q) _ ⟨e.edge, rfl⟩
  obtain ⟨inv⟩ := hm (𝟙 ⦋1⦌)
  let ei : e.InvStruct := inv.ofEq rfl
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv ei.inv))

private theorem mono_of_rlp_pre_self {A B : SSet.{u}} (i : A ⟶ B)
    (h : (monomorphisms SSet).rlp ((pre i).app A)) : Mono i := by
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms h
  let v := functionSpaceVertexEquiv A A (𝟙 A)
  let f := (functionSpaceVertexEquiv B A).symm (s.app (Opposite.op ⦋0⦌) v)
  have hf : i ≫ f = 𝟙 A := by
    apply (functionSpaceVertexEquiv A A).injective
    rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    exact congrArg (fun g ↦ g.app (Opposite.op ⦋0⦌) v) hs
  exact (show IsSplitMono i from ⟨⟨f, hf⟩⟩).mono

-- Collapsing the walking isomorphism is a categorical equivalence.
-- Restriction cannot hit its identity map, so monicity is essential.
example :
    let I := coherentIso.{0}
    let i := terminal.from I
    categoricalEquivalences i ∧ ¬ Mono i ∧
      ¬ (monomorphisms SSet).rlp ((pre i).app I) := by
  intro I i
  have hn : ¬ Mono i := by
    intro h
    have he : yonedaEquiv.symm coherentIso.x₀.{0} = yonedaEquiv.symm coherentIso.x₁ :=
      (cancel_mono i).1 (terminal.hom_ext _ _)
    exact Bool.false_ne_true (congrArg (fun x : I _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0))
      (yonedaEquiv.symm.injective he))
  refine ⟨categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from, hn, ?_⟩
  exact fun h ↦ hn (mono_of_rlp_pre_self i h)

end SSet
