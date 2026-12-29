module

public import RiehlVerity.InfinityCosmos.SlicedCotensors
public import RiehlVerity.InfinityCosmos.FiberedEquivalence
public import RiehlVerity.InfinityCosmos.RepresentableEquivalenceOfInverse

/-!
# Sliced ∞-cosmoi

[Riehl–Verity, Elements, Proposition 1.2.22](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=38),
with the [axioms of Definition 1.2.1](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=29).
The domain functor creates the required connected limits. Products and
cotensors use diagonal pullbacks. The Leibniz map is itself a pullback
of the ambient Leibniz map. The equivalence criterion uses the fibered
inverse construction of Proposition 3.6.4(ii).
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory Opposite

universe v u w w'

namespace LeanFormalizations.InfinityCosmos.Slice

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {K : InfinityCosmos C} {B : C}



open SimplicialCotensor

omit [SimplicialCategory C] in
/-- Pasting argument for the induced map into a pullback. If both vertical
faces over the postcomposition maps are pullbacks, the comparison on
Leibniz maps is a pullback too. -/
theorem leibnizBaseChange {A P Q Z R A' P' Q' Z' R' : C}
    {a : A ⟶ P} {b : A ⟶ Q} {k : P ⟶ Z} {l : Q ⟶ Z}
    {r : R ⟶ P} {s : R ⟶ Q} {m : A ⟶ R}
    {a' : A' ⟶ P'} {b' : A' ⟶ Q'} {k' : P' ⟶ Z'} {l' : Q' ⟶ Z'}
    {r' : R' ⟶ P'} {s' : R' ⟶ Q'} {m' : A' ⟶ R'}
    {v : A' ⟶ A} {u : P' ⟶ P} {t : Q' ⟶ Q} {w : Z' ⟶ Z}
    (h : IsPullback r s k l) (h' : IsPullback r' s' k' l')
    (hb : IsPullback v b' b t) (hk : IsPullback u k' k w)
    (ha : a' ≫ u = v ≫ a) (hl : l' ≫ w = t ≫ l)
    (hr : m ≫ r = a) (hs : m ≫ s = b)
    (hr' : m' ≫ r' = a') (hs' : m' ≫ s' = b') :
    ∃ j : R' ⟶ R, IsPullback v m' m j := by
  have hc : (r' ≫ u) ≫ k = (s' ≫ t) ≫ l := by
    rw [Category.assoc, hk.w, h'.w_assoc, hl, Category.assoc]
  let j := h.lift _ _ hc
  have jr : j ≫ r = r' ≫ u := h.lift_fst _ _ _
  have js : j ≫ s = s' ≫ t := h.lift_snd _ _ _
  have hj : IsPullback j s' s t := by
    refine IsPullback.of_right ?_ js h
    rw [jr, ← hl]
    exact h'.paste_horiz hk
  refine ⟨j, IsPullback.of_bot ?_ ?_ hj⟩
  · rw [hs', hs]
    exact hb
  · apply h.hom_ext
    · rw [Category.assoc, hr, Category.assoc, jr, ← Category.assoc, hr', ha]
    · rw [Category.assoc, hs, Category.assoc, js, ← Category.assoc, hs', hb.w]

section

variable {I J : SSet.{v}} (i : I ⟶ J) [Mono i] {p q : K.Slice B} (f : p ⟶ q)
    (hf : fibrations K B f)

include hf

omit [Mono i] in
theorem leibnizLimit :
    HasConicalPullback SSet.{v} ((cotensor I p).postcompose (cotensor I q) f)
      ((cotensor J q).restrict (cotensor I q) i) :=
  conicalPullback _ _ (postFibration I hf)


theorem leibnizFibration :
    letI : HasPullback ((cotensor I p).postcompose (cotensor I q) f)
        ((cotensor J q).restrict (cotensor I q) i) := (leibnizLimit i f hf).toHasLimit
    fibrations K B ((cotensor J p).leibnizMap (cotensor I p) (cotensor J q) (cotensor I q)
      i f) := by
  let u := (cotensor I p).postcompose (cotensor I q) f
  let v := (cotensor J q).restrict (cotensor I q) i
  let U := (K.cotensor I p.left).postcompose (K.cotensor I q.left) f.left
  let V := (K.cotensor J q.left).restrict (K.cotensor I q.left) i
  let D := domain K B
  let := leibnizLimit i f hf
  let := K.leibnizPullback i f.left hf
  let := createsPullback u v (postFibration I hf)
  let := ambientPullback u v (postFibration I hf)
  let m := (K.cotensor J p.left).leibnizMap (K.cotensor I p.left)
    (K.cotensor J q.left) (K.cotensor I q.left) i f.left
  let m' := (cotensor J p).leibnizMap (cotensor I p) (cotensor J q) (cotensor I q) i f
  have hr : m' ≫ pullback.fst u v = (cotensor J p).restrict (cotensor I p) i :=
    pullback.lift_fst _ _ _
  have hs : m' ≫ pullback.snd u v = (cotensor J p).postcompose (cotensor J q) f :=
    pullback.lift_snd _ _ _
  obtain ⟨_, h⟩ := leibnizBaseChange (m := m) (m' := D.map m')
    (IsPullback.of_hasPullback U V) ((IsPullback.of_hasPullback u v).map D)
    (postSquare J f) (postSquare I f) (restrict_inclusion p i) (restrict_inclusion q i)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    ((D.map_comp _ _).symm.trans (congrArg D.map hr))
    ((D.map_comp _ _).symm.trans (congrArg D.map hs))
  exact K.isofibration_of_isPullback h (K.isofibration_leibnizMap i f.left hf)

end


/-- Riehl–Verity, 1.2.22. The ∞-cosmos of isofibrations over a fixed base. -/
def sliced (K : InfinityCosmos C) (B : C) : InfinityCosmos (K.Slice B) where
  isofibrations := fibrations K B
  functorSpaceQuasicategory := Slice.functorSpaceQuasicategory
  terminal := by
    let := conicalProducts K B
    infer_instance
  products := (conicalProducts K B).hasConicalLimitsOfShape
  pullback := conicalPullback
  tower := conicalTower
  cotensor := Slice.cotensor
  isofibration_of_isIso f := K.isofibration_of_isIso ((domain K B).map f)
  isofibration_to_terminal := toTerminal
  isofibration_comp hf hg := K.isofibration_comp hf hg
  isofibration_piMap f hf := productClosure _ f hf
  isofibration_of_isPullback h hf := baseChange _ _ h hf
  isofibration_towerProjection D _ h := towerProjection D h
  leibnizPullback i _ _ _ f hf := leibnizLimit i f hf
  isofibration_leibnizMap i _ _ _ f hf := leibnizFibration i f hf
  representable_isofibration := representable

variable {p q : K.Slice B} (f : p ⟶ q)

theorem isofibration_iff : (sliced K B).isofibrations f ↔ K.isofibrations f.left :=
  Iff.rfl

open HomotopyTwoCategory

/-- Equivalence in the sliced cosmos is detected on the arrow of domains. -/
theorem equivalence_iff : IsRepresentableEquivalence f ↔ IsRepresentableEquivalence f.left := by
  constructor
  · intro h
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ :=
      (isRepresentableEquivalence_iff_exists_inverse (sliced K B) f).mp h
    exact isRepresentableEquivalence_of_inverse K (g := (show q ⟶ p from g).left)
      ((ambient p p).mapIso η) ((ambient q q).mapIso ε)
  · intro h
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (isRepresentableEquivalence_iff_exists_inverse K f.left).mp h
    obtain ⟨s, d, _, _, _, h₁, h₂, _⟩ := reflectsEquivalence f (g := g) η ε
    have u := d.unit
    have v := d.counit
    rw [h₁, h₂] at u v
    exact isRepresentableEquivalence_of_inverse (sliced K B) (g := s.right) u v

end

end LeanFormalizations.InfinityCosmos.Slice
