module

public import LeanFormalizations.CategoryTheory.BatchInversion

/-!
# Localized maps out of the batch pushout

In the [proof of HTT A.3.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=911)
strict extensions need not be unique. Rectify a localized equality on the old
source by homotopy extension. The two inclusions of the double attachment have
the same image in the localization because their common retraction inverts the
second attachment. This proves uniqueness in the localized Hom set.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe w v u

namespace LeanFormalizations.BatchInversion

open InversionPushout
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {M : Type u} [Category.{v} M] [ModelCategory M] {H : Type*} [Category* H]
  (Q : M ⥤ H) [Q.IsLocalization (weakEquivalences M)]

/-- Keep the localized class of `b` while making its restriction equal to the
prescribed map on the nose. Only the domain of the cofibration must be cofibrant. -/
theorem rectify {A B D : M} (i : A ⟶ B) [Cofibration i] [IsCofibrant A] [IsFibrant D]
    (b : B ⟶ D) (a : A ⟶ D) (h : Q.map (i ≫ b) = Q.map a) :
    ∃ b' : B ⟶ D, i ≫ b' = a ∧ Q.map b' = Q.map b := by
  obtain ⟨P, hgood, ⟨p⟩⟩ := ((RightHomotopyRel.iff_map_eq Q A D).2 h).exists_good_pathObject
  obtain ⟨b', s, hs⟩ := p.homotopy_extension i b rfl
  refine ⟨b', ?_, ((RightHomotopyRel.factorsThroughLocalization M s.rightHomotopyRel).map_eq Q).symm⟩
  have e := congrArg (· ≫ P.p₁) hs
  simpa only [Category.assoc, s.h₁, p.h₁] using e

variable {I : Type w} [HasCoproductsOfShape I M] {A E C D : M} (j : A ⟶ E)
  [Cofibration j] (f : copies I A ⟶ C)

omit [Cofibration j] in
/-- Equal strict restrictions give equal localized maps if attaching the same
family again is weakly invertible. No homotopy-class representation is used here. -/
theorem eq_of_equal_restrictions [WeakEquivalence (unit j (f ≫ unit j f))]
    (a b : obj j f ⟶ D) (e : unit j f ≫ a = unit j f ≫ b) : Q.map a = Q.map b := by
  let u := unit j f
  let v := unit j (f ≫ u)
  let t := targetMap f (family I j) u (f' := f ≫ u) rfl
  have s : IsPushout u u v t := target_isPushout f (family I j) u rfl
  let fold := s.desc (𝟙 _) (𝟙 _) rfl
  have h₁ : v ≫ fold = 𝟙 _ := s.inl_desc ..
  have h₂ : t ≫ fold = 𝟙 _ := s.inr_desc ..
  let _ := Localization.inverts Q (weakEquivalences M) v (mem_weakEquivalences v)
  have : IsIso (Q.map v ≫ Q.map fold) := by rw [← Q.map_comp, h₁, Q.map_id]; infer_instance
  let _ := IsIso.of_isIso_comp_left (Q.map v) (Q.map fold)
  have eq : Q.map v = Q.map t := (cancel_mono (Q.map fold)).1 (by rw [← Q.map_comp, ← Q.map_comp, h₁, h₂])
  let m := s.desc a b e
  rw [← show v ≫ m = a from s.inl_desc .., ← show t ≫ m = b from s.inr_desc ..,
    Q.map_comp, Q.map_comp, eq]

variable (P : ∀ {X : M}, (A ⟶ X) → Prop)
  (post : ∀ {X Y : M} (m : A ⟶ X) (p : X ⟶ Y), P m → P (m ≫ p)) (hj : P j) (test : AllTest j P)

include post hj test in
/-- Localized injectivity on cofibrant sources and fibrant targets. -/
theorem inj_cof_fib [IsCofibrant C] (D : M) [IsFibrant D] :
    Function.Injective (fun a : Q.obj (obj j f) ⟶ Q.obj D ↦ Q.map (unit j f) ≫ a) := by
  let _ := isCofibrant_of_cofibration (unit j f)
  let _ := second_weak j f P post hj test
  intro a b eq
  obtain ⟨a,rfl⟩ := map_surjective_of_isLocalization Q _ _ a
  obtain ⟨b,rfl⟩ := map_surjective_of_isLocalization Q _ _ b
  obtain ⟨a', ha', ha⟩ := rectify Q (unit j f) a (unit j f ≫ b) (by simpa only [Q.map_comp] using eq)
  exact ha.symm.trans (eq_of_equal_restrictions Q j f a' b ha')

include post hj test in
/-- Test every representative of each original marked composite. In particular
the range statement does not select a representative that happens to invert it. -/
theorem image_cof_fib [IsCofibrant A] [IsCofibrant C] [IsFibrant D] (h : Q.obj C ⟶ Q.obj D) :
    (∃ b, Q.map (unit j f) ≫ b = h) ↔ ∀ (i : I) (m : A ⟶ D),
      Q.map m = Q.map (mark f i) ≫ h → P m := by
  let _ := isCofibrant_of_cofibration (unit j f)
  constructor
  · rintro ⟨b,rfl⟩ i m hm
    obtain ⟨b,rfl⟩ := map_surjective_of_isLocalization Q _ _ b
    have eq : Q.map (j ≫ leg j f i ≫ b) = Q.map m := by
      rw [hm, ← Q.map_comp_assoc, attaching]; simp
    obtain ⟨k,hk,_⟩ := rectify Q j (leg j f i ≫ b) m eq
    rw [← hk]; exact post _ _ hj
  · intro e
    obtain ⟨a,rfl⟩ := map_surjective_of_isLocalization Q _ _ h
    obtain ⟨b,hb⟩ := (strict_iff j f P post hj test a).2 fun i ↦ e i _ (Q.map_comp _ _)
    exact ⟨Q.map b, (Q.map_comp _ _).symm.trans (congrArg Q.map hb)⟩

/-- A coproduct of copies of a cofibrant object is cofibrant, including the empty coproduct. -/
theorem copies_cofibrant (I : Type w) [HasCoproductsOfShape I M] (A : M) [IsCofibrant A] :
    IsCofibrant (copies I A) := by
  let s : copies I (⊥_ M) ⟶ copies I A := family I (initial.to A)
  have hi : IsInitial (copies I (⊥_ M)) := IsInitial.ofUniqueHom
    (fun X ↦ Sigma.desc fun _ : I ↦ initial.to X) (by intro X f; apply Sigma.hom_ext; intro i; apply initial.hom_ext)
  exact (isCofibrant_iff_of_isInitial s hi).2 (inferInstanceAs (Cofibration (family I (initial.to A))))

variable [(weakEquivalences M).IsStableUnderCobaseChangeAgainst (cofibrations M)]

include post hj test in
/-- The universal property on actual localized Hom sets. For *any* weak equivalence
from the target to a fibrant object, *every* representative of each marked composite
must satisfy `P`. Such representatives exist by cofibrancy of the mark domain.
There is no cofibrancy assumption on the marked source object `C`. -/
theorem localized_mapping [IsCofibrant A] {Y : M} (r : D ⟶ Y) [WeakEquivalence r] [IsFibrant Y] :
    Function.Injective (fun b : Q.obj (obj j f) ⟶ Q.obj D ↦ Q.map (unit j f) ≫ b) ∧
    ∀ h : Q.obj C ⟶ Q.obj D, (∃ b, Q.map (unit j f) ≫ b = h) ↔
      ∀ (i : I) (m : A ⟶ Y), Q.map m = Q.map (mark f i) ≫ h ≫ Q.map r → P m := by
  let R := factorizationData (cofibrations M) (trivialFibrations M) f
  let _ : Cofibration R.i := (cofibration_iff _).2 R.hi
  let _ : WeakEquivalence R.p := (mem_trivialFibrations_iff _).1 R.hp |>.2
  let _ := copies_cofibrant I A
  let _ := isCofibrant_of_cofibration R.i
  let t := targetMap R.i (family I j) R.p R.fac
  let _ : WeakEquivalence t := target_weak R.i (family I j) R.p R.fac
  let _ := Localization.inverts Q (weakEquivalences M) R.p (mem_weakEquivalences R.p)
  let _ := Localization.inverts Q (weakEquivalences M) t (mem_weakEquivalences t)
  let _ := Localization.inverts Q (weakEquivalences M) r (mem_weakEquivalences r)
  let e := Iso.homCongr (asIso (Q.map R.p)).symm (asIso (Q.map r))
  let e' := Iso.homCongr (asIso (Q.map t)).symm (asIso (Q.map r))
  have square : Q.map (unit j R.i) ≫ Q.map t = Q.map R.p ≫ Q.map (unit j f) := by
    rw [← Q.map_comp, ← Q.map_comp, show unit j R.i ≫ t = R.p ≫ unit j f from inl_targetMap ..]
  have comm (b : Q.obj (obj j f) ⟶ Q.obj D) : Q.map (unit j R.i) ≫ e' b = e (Q.map (unit j f) ≫ b) := by
    change Q.map (unit j R.i) ≫ Q.map t ≫ b ≫ Q.map r = Q.map R.p ≫ (Q.map (unit j f) ≫ b) ≫ Q.map r
    rw [← Category.assoc, square]; simp only [Category.assoc]
  have marked (i : I) (h : Q.obj C ⟶ Q.obj D) :
      Q.map (mark R.i i) ≫ e h = Q.map (mark f i) ≫ h ≫ Q.map r := by
    change Q.map (mark R.i i) ≫ Q.map R.p ≫ h ≫ Q.map r = _
    rw [← Q.map_comp_assoc, show mark R.i i ≫ R.p = mark f i from (Category.assoc ..).trans (congrArg (Sigma.ι (fun _ : I ↦ A) i ≫ ·) R.fac)]
  constructor
  · intro a b hab
    apply e'.injective; apply inj_cof_fib Q j R.i P post hj test Y
    exact (comm a).trans ((congrArg e hab).trans (comm b).symm)
  · intro h
    have range_iff : (∃ b, Q.map (unit j f) ≫ b = h) ↔ ∃ b, Q.map (unit j R.i) ≫ b = e h := by
      constructor
      · rintro ⟨b,rfl⟩; exact ⟨e' b, comm b⟩
      · rintro ⟨b,hb⟩; refine ⟨e'.symm b, e.injective ?_⟩
        rw [← comm, e'.apply_symm_apply, hb]
    rw [range_iff, image_cof_fib Q j R.i P post hj test]; simp only [marked]

end
end LeanFormalizations.BatchInversion
