module

public import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Sequential composition of categorical anodyne extensions

The restriction tests on equivalence cores can be expressed as left
lifting tests against maps of internal homs. This supplies the sequential
composition used in the skeletal argument of HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra BraidedCategory
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet

open LeanFormalizations.Quasicategories

noncomputable section

private def kanRestrictionTests : MorphismProperty SSet.{u} :=
  fun _ _ p ↦ ∃ (K L Q : SSet.{u}) (_ : K.KanComplex) (_ : L.KanComplex)
    (_ : Q.Quasicategory) (k : K ⟶ L) (_ : Mono k),
    Nonempty (Arrow.mk p ≅ Arrow.mk ((pre k).app Q))

private def transposeCylinder {K A Q : SSet.{u}} (h : K ⟶ (ihom A).obj Q) :
    A ⟶ (ihom K).obj Q :=
  curry ((β_ K A).hom ≫ uncurry h)

private theorem transposeCylinder_twice {K A Q : SSet.{u}} (h : K ⟶ (ihom A).obj Q) :
    transposeCylinder (transposeCylinder h) = h := by
  simp [transposeCylinder, ← Category.assoc]

private theorem transposeCylinder_restrict {K L A Q : SSet.{u}} (k : K ⟶ L)
    (h : L ⟶ (ihom A).obj Q) :
    transposeCylinder (k ≫ h) = transposeCylinder h ≫ (pre k).app Q := by
  simp only [transposeCylinder, uncurry_natural_left, curry_pre_app, ← Category.assoc]
  rw [braiding_naturality_left]

private theorem transposeCylinder_pre {K A B Q : SSet.{u}} (i : A ⟶ B)
    (h : K ⟶ (ihom B).obj Q) :
    transposeCylinder (h ≫ (pre i).app Q) = i ≫ transposeCylinder h := by
  simp only [transposeCylinder, uncurry_pre_app, ← curry_natural_left, ← Category.assoc]
  rw [braiding_naturality_right]

/-- Transpose a lifting problem between two restriction maps into the same simplicial set. -/
theorem hasLiftingProperty_pre_swap {A B K L Q : SSet.{u}}
    (i : A ⟶ B) (k : K ⟶ L) (h : HasLiftingProperty k ((pre i).app Q)) :
    HasLiftingProperty i ((pre k).app Q) where
  sq_hasLift {a b} sq := by
    have t : CommSq (transposeCylinder b) k ((pre i).app Q) (transposeCylinder a) := by
      constructor
      rw [← transposeCylinder_pre, ← transposeCylinder_restrict, ← sq.w]
    let : HasLiftingProperty k ((pre i).app Q) := h
    refine ⟨⟨⟨transposeCylinder t.lift, ?_, ?_⟩⟩⟩
    · rw [← transposeCylinder_pre, t.fac_right, transposeCylinder_twice]
    · rw [← transposeCylinder_restrict, t.fac_left, transposeCylinder_twice]

private theorem hasLiftingProperty_pre_of_categoricalAnodyne {A B K L Q : SSet.{u}}
    [K.KanComplex] [L.KanComplex] [Q.Quasicategory] {i : A ⟶ B} (k : K ⟶ L) [Mono k]
    (hi : categoricalAnodyneExtensions i) : HasLiftingProperty i ((pre k).app Q) := by
  apply hasLiftingProperty_pre_swap
  let p := (pre i).app Q
  let : Mono i := hi.1
  have hp := rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
    (quasicategoryIsofibrations_pre_of_mono i Q) ((categoricalEquivalences_iff_pre i).1 hi.2 Q)
  constructor
  intro a b sq
  let a' := (equivalenceCoreLiftEquiv K _).symm a
  let b' := (equivalenceCoreLiftEquiv L _).symm b
  have ha : a' ≫ (equivalenceCore ((ihom B).obj Q)).ι = a :=
    (equivalenceCoreLiftEquiv K _).apply_symm_apply a
  have hb : b' ≫ (equivalenceCore ((ihom A).obj Q)).ι = b :=
    (equivalenceCoreLiftEquiv L _).apply_symm_apply b
  have s : CommSq a' k (equivalenceCoreMap p) b' := by
    constructor
    apply (cancel_mono (equivalenceCore ((ihom A).obj Q)).ι).1
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, ha, sq.w, Category.assoc, hb]
  let := hp k (show Mono k from inferInstance)
  refine ⟨⟨⟨s.lift ≫ (equivalenceCore ((ihom B).obj Q)).ι, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, s.fac_left, ha]
  · rw [Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc, s.fac_right, hb]

private theorem core_rlp_of_kan_tests {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y)
    (h : ∀ {K L : SSet.{u}} [K.KanComplex] [L.KanComplex] (k : K ⟶ L) [Mono k],
      HasLiftingProperty k p) :
    (monomorphisms SSet.{u}).rlp (equivalenceCoreMap p) := by
  intro K L k hk
  constructor
  intro a b sq
  let A := equivalenceCore X
  let B := equivalenceCore Y
  let : (A : SSet.{u}).KanComplex := kanComplex_equivalenceCore X
  let : (B : SSet.{u}).KanComplex := kanComplex_equivalenceCore Y
  let q := equivalenceCoreMap p
  let J := SSet.modelCategoryQuillen.J.{u}
  let f := factorizationData J.rlp.llp J.rlp (terminal.from K)
  let : f.Z.KanComplex := by
    apply (isFibrant_iff _).2
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    rw [← terminalIsTerminal.hom_ext f.p (terminal.from f.Z)]
    exact f.hp
  have s₁ : CommSq a f.i (terminal.from (A : SSet.{u})) (terminal.from f.Z) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let := f.hi _ ((SSet.modelCategoryQuillen.fibration_iff _).1
    (show Fibration (terminal.from (A : SSet.{u})) from inferInstance))
  let a' := s₁.lift
  let P := pushout k f.i
  let b' : P ⟶ B := pushout.desc b (a' ≫ q) (by
    rw [← Category.assoc, s₁.fac_left, sq.w])
  let g := factorizationData J.rlp.llp J.rlp (terminal.from P)
  let : g.Z.KanComplex := by
    apply (isFibrant_iff _).2
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    rw [← terminalIsTerminal.hom_ext g.p (terminal.from g.Z)]
    exact g.hp
  have s₂ : CommSq b' g.i (terminal.from (B : SSet.{u})) (terminal.from g.Z) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let := g.hi _ ((SSet.modelCategoryQuillen.fibration_iff _).1
    (show Fibration (terminal.from (B : SSet.{u})) from inferInstance))
  let k' := pushout.inr k f.i ≫ g.i
  let : Mono k := hk
  let : Mono g.i := by
    change (monomorphisms SSet.{u}) g.i
    rw [← boundary_rlp_llp_eq_monomorphisms, ← SSet.rlp_monomorphisms]
    exact antitone_llp (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms) _ g.hi
  let : Mono k' :=
    have : Mono (pushout.inr k f.i) :=
      (monomorphisms SSet.{u}).of_isPushout (IsPushout.of_hasPushout k f.i).flip hk
    mono_comp _ _
  let b'' := s₂.lift
  have s₃ : CommSq (a' ≫ A.ι) k' p (b'' ≫ B.ι) := by
    constructor
    rw [Category.assoc, ← equivalenceCoreMap_ι, ← Category.assoc]
    change a' ≫ q ≫ B.ι = (pushout.inr k f.i ≫ g.i) ≫ b'' ≫ B.ι
    rw [Category.assoc (pushout.inr _ _), show g.i ≫ b'' ≫ B.ι = b' ≫ B.ι
      from s₂.fac_left_assoc B.ι]
    dsimp [b']
    rw [pushout.inr_desc_assoc, Category.assoc]
  let := h k'
  let l := (equivalenceCoreLiftEquiv g.Z X).symm s₃.lift
  have hl : l ≫ A.ι = s₃.lift := (equivalenceCoreLiftEquiv g.Z X).apply_symm_apply s₃.lift
  have h₁ : k' ≫ l = a' := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hl, s₃.fac_left]
  have h₂ : l ≫ q = b'' := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, hl, s₃.fac_right]
  refine ⟨⟨⟨pushout.inl k f.i ≫ g.i ≫ l, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, pushout.condition, Category.assoc, ← Category.assoc
      (pushout.inr _ _) g.i, h₁, s₁.fac_left]
  · change (pushout.inl k f.i ≫ g.i ≫ l) ≫ q = b
    rw [Category.assoc, Category.assoc, h₂]
    rw [show g.i ≫ b'' = b' from s₂.fac_left]
    dsimp [b']
    rw [pushout.inl_desc]

private theorem categoricalAnodyneExtensions_eq_kanTests :
    categoricalAnodyneExtensions.{u} = monomorphisms _ ⊓ kanRestrictionTests.llp := by
  ext A B i
  constructor
  · intro hi
    refine ⟨hi.1, ?_⟩
    intro K L p hp
    obtain ⟨K', L', Q, hK, hL, hQ, k, hk, ⟨e⟩⟩ := hp
    exact (HasLiftingProperty.iff_of_arrow_iso_right i e).2
      (hasLiftingProperty_pre_of_categoricalAnodyne k hi)
  · rintro ⟨hm, hi⟩
    refine ⟨hm, ?_⟩
    intro Q hQ
    refine bijective_hoIsoClasses_of_rlp_equivalenceCoreMap
      (core_rlp_of_kan_tests ((pre i).app Q) (fun {K L} hK hL k hk ↦ ?_))
    apply hasLiftingProperty_pre_swap k i
    exact hi _ ⟨K, L, Q, hK, hL, hQ, k, hk, ⟨Iso.refl _⟩⟩

private abbrev stepHom (n : ℕ) : n ⟶ n + 1 := homOfLE (Nat.le_add_right n 1)

/-- The actual relative attaching map at the successor of a sequential diagram. -/
abbrev relativeStage {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G) (n : ℕ) :
    pushout (η.app n) (F.map (homOfLE (Nat.le_add_right n 1))) ⟶ G.obj (n + 1) :=
  pushout.desc (G.map (homOfLE (Nat.le_add_right n 1))) (η.app (n + 1))
    (η.naturality (homOfLE (Nat.le_add_right n 1))).symm

private theorem sequential_relative_hasLiftingProperty {F G : ℕ ⥤ SSet.{u}}
    (η : F ⟶ G) {X Y : SSet.{u}} (p : X ⟶ Y)
    (h₀ : HasLiftingProperty (η.app 0) p)
    (hstep : ∀ n, HasLiftingProperty (relativeStage η n) p) :
    HasLiftingProperty (colimMap η) p where
  sq_hasLift {a b} sq := by
    let l (n : ℕ) := colimit.ι F n ≫ a
    let r (n : ℕ) := colimit.ι G n ≫ b
    have hsq (n : ℕ) : CommSq (l n) (η.app n) p (r n) := by
      constructor
      simp only [l, r, Category.assoc, ← ι_colimMap_assoc, sq.w]
    have glue (n : ℕ) (q : {g : G.obj n ⟶ X // η.app n ≫ g = l n ∧ g ≫ p = r n}) :
        η.app n ≫ q.val = F.map (stepHom n) ≫ l (n + 1) := by
      rw [q.property.1]
      exact (colimit.w_assoc F (stepHom n) a).symm
    let assemble (n : ℕ) (q : {g : G.obj n ⟶ X //
        η.app n ≫ g = l n ∧ g ≫ p = r n}) :
        CommSq (pushout.desc q.val (l (n + 1)) (glue n q))
          (relativeStage η n) p (r (n + 1)) := by
      constructor
      apply pushout.hom_ext
      · simp only [pushout.inl_desc_assoc, q.property.2, r, colimit.w_assoc]
      · simp only [pushout.inr_desc_assoc, (hsq (n + 1)).w]
    let : HasLiftingProperty (η.app 0) p := h₀
    let extend (n : ℕ) (q : {g : G.obj n ⟶ X // η.app n ≫ g = l n ∧ g ≫ p = r n}) :
        {g : G.obj (n + 1) ⟶ X // η.app (n + 1) ≫ g = l (n + 1) ∧ g ≫ p = r (n + 1)} :=
      let t := assemble n q
      let : HasLiftingProperty (relativeStage η n) p := hstep n
      ⟨t.lift, by
        have hl := congrArg (pushout.inr (η.app n) (F.map (stepHom n)) ≫ ·) t.fac_left
        simpa only [relativeStage, pushout.inr_desc_assoc, pushout.inr_desc] using hl,
        t.fac_right⟩
    let lifts : ∀ n, {g : G.obj n ⟶ X // η.app n ≫ g = l n ∧ g ≫ p = r n} :=
      Nat.rec ⟨(hsq 0).lift, (hsq 0).fac_left, (hsq 0).fac_right⟩ extend
    have succ (n : ℕ) : G.map (stepHom n) ≫ (lifts (n + 1)).val = (lifts n).val := by
      let : HasLiftingProperty (relativeStage η n) p := hstep n
      have h := congrArg (pushout.inl (η.app n) (F.map (stepHom n)) ≫ ·)
        (assemble n (lifts n)).fac_left
      change G.map (stepHom n) ≫ (assemble n (lifts n)).lift = (lifts n).val
      simpa only [relativeStage, pushout.inl_desc_assoc, pushout.inl_desc] using h
    let τ : G ⟶ (Functor.const ℕ).obj X :=
      NatTrans.ofSequence (fun n ↦ (lifts n).val) (by
        intro n
        simpa using succ n)
    let m := colimit.desc G ⟨X, τ⟩
    refine ⟨⟨⟨m, colimit.hom_ext (fun n ↦ ?_), colimit.hom_ext (fun n ↦ ?_)⟩⟩⟩
    · have hm : colimit.ι G n ≫ m = (lifts n).val := colimit.ι_desc _ _
      rw [ι_colimMap_assoc, hm]
      exact (lifts n).property.1
    · have hm : colimit.ι G n ≫ m = (lifts n).val := colimit.ι_desc _ _
      rw [← Category.assoc, hm]
      exact (lifts n).property.2

/-- A sequential map with categorical anodyne relative attachments
induces a categorical equivalence on the colimits. -/
theorem categoricalEquivalences_colimMap_of_categoricalAnodyneStages
    {F G : ℕ ⥤ SSet.{u}} (η : F ⟶ G)
    (h₀ : categoricalAnodyneExtensions (η.app 0))
    (hstep : ∀ n, categoricalAnodyneExtensions (relativeStage η n)) :
    categoricalEquivalences (colimMap η) := by
  have h : kanRestrictionTests.llp (colimMap η) := by
    intro X Y p hp
    apply sequential_relative_hasLiftingProperty η p
    · rw [categoricalAnodyneExtensions_eq_kanTests] at h₀
      exact h₀.2 p hp
    · intro n
      have hn := hstep n
      rw [categoricalAnodyneExtensions_eq_kanTests] at hn
      exact hn.2 p hp
  intro Q hQ
  refine bijective_hoIsoClasses_of_rlp_equivalenceCoreMap
    (core_rlp_of_kan_tests ((pre (colimMap η)).app Q) (fun {K L} hK hL k hk ↦ ?_))
  apply hasLiftingProperty_pre_swap k (colimMap η)
  exact h _ ⟨K, L, Q, hK, hL, hQ, k, hk, ⟨Iso.refl _⟩⟩

end

end SSet
