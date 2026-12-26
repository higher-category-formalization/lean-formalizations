/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Adapted from the single-model case of Tau Ceti, Algebra/Homology/AcyclicModels.lean,
revision aa3cfad1274c06cff25f2b58848498b3c3f68d0f.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Acyclic models for the cubical chain comparison

A natural presentation of a chain functor by one model in each degree
lets us extend an augmentation-preserving map and homotope any two
such extensions. The target need only be acyclic on the source's models.
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp

universe u v w

namespace CubicalComparison.AcyclicModels

variable {C : Type w} [Category.{v} C] {k : Type u} [Ring k]

/-- A functor to chain complexes is **free on models** when, in each degree `n`, every element
of `Fₙ(X)` is a combination `Σ aσ • F(σ)(uₙ)` of the images of a generator `uₙ ∈ Fₙ(Mₙ)` on a
model `Mₙ`, with coefficients `σ ↦ aσ` depending linearly and naturally on the element. -/
structure ModelPresentation (F : C ⥤ ChainComplex (ModuleCat.{u} k) ℕ) where
  /-- The model in degree `n`. -/
  model : ℕ → C
  /-- The generator in degree `n`, a chain of the model. -/
  gen (n : ℕ) : (F.obj (model n)).X n
  /-- The coefficients of a chain in terms of the images of the generator. -/
  coord (X : C) (n : ℕ) : (F.obj X).X n →ₗ[k] ((model n ⟶ X) →₀ k)
  /-- The coefficients are natural. -/
  coord_map {X Y : C} (f : X ⟶ Y) (n : ℕ) (x : (F.obj X).X n) :
    coord Y n ((F.map f).f n x) = mapDomain (· ≫ f) (coord X n x)
  /-- Every chain is the combination of the images of the generator with its coefficients. -/
  sum_coord (X : C) (n : ℕ) (x : (F.obj X).X n) :
    (coord X n x).sum (fun σ a ↦ a • (F.map σ).f n (gen n)) = x

/-- A functor to chain complexes is **acyclic on the models** `M` for the augmentation `ε` when,
on every model, its cycles of positive degree are boundaries and its `0`-chains of augmentation
zero are boundaries. -/
structure IsAcyclicOn (G : C ⥤ ChainComplex (ModuleCat.{u} k) ℕ) (M : ℕ → C)
    (ε : ∀ X : C, (G.obj X).X 0 →ₗ[k] k) : Prop where
  /-- Every cycle of positive degree on a model is a boundary. -/
  exists_d_eq_of_d_eq_zero (n q : ℕ) (z : (G.obj (M n)).X (q + 1))
    (hz : (G.obj (M n)).d (q + 1) q z = 0) : ∃ b, (G.obj (M n)).d (q + 2) (q + 1) b = z
  /-- Every `0`-chain of augmentation zero on a model is a boundary. -/
  exists_d_eq_of_augment_eq_zero (n : ℕ) (z : (G.obj (M n)).X 0) (hz : ε (M n) z = 0) :
    ∃ b, (G.obj (M n)).d 1 0 b = z

private theorem comm_apply {K L : ChainComplex (ModuleCat.{u} k) ℕ}
    (φ : K ⟶ L) (i j : ℕ) (x : K.X i) :
    L.d i j (φ.f i x) = φ.f j (K.d i j x) := by
  rw [← ModuleCat.comp_apply, φ.comm, ModuleCat.comp_apply]

private theorem d_comp_d_apply (K : ChainComplex (ModuleCat.{u} k) ℕ)
    (i j l : ℕ) (x : K.X i) : K.d j l (K.d i j x) = 0 := by
  rw [← ModuleCat.comp_apply, K.d_comp_d]
  rfl

variable {F G : C ⥤ ChainComplex (ModuleCat.{u} k) ℕ}

namespace ModelPresentation

variable (B : ModelPresentation F)

/-- The natural map `Fₙ(X) → Gₘ(X)` determined by an element `t ∈ Gₘ(Mₙ)`:
`Σ aσ • F(σ)(uₙ) ↦ Σ aσ • G(σ)(t)`. -/
def extend {m n : ℕ} (t : (G.obj (B.model n)).X m) (X : C) : (F.obj X).X n →ₗ[k] (G.obj X).X m :=
  linearCombination k (fun σ ↦ ((G.map σ).f m).hom t) ∘ₗ B.coord X n

/-- The value of `extend` on an element, as a combination of the images of `t`. -/
theorem extend_apply {m n : ℕ} (t : (G.obj (B.model n)).X m) (X : C) (x : (F.obj X).X n) :
    B.extend t X x = (B.coord X n x).sum fun σ a ↦ a • (G.map σ).f m t := by
  simp [extend, linearCombination_apply]

/-- The map determined by elements on the models is natural. -/
theorem extend_map {m n : ℕ} (t : (G.obj (B.model n)).X m) {X Y : C} (f : X ⟶ Y)
    (x : (F.obj X).X n) : B.extend t Y ((F.map f).f n x) = (G.map f).f m (B.extend t X x) := by
  rw [extend_apply, extend_apply, B.coord_map,
    sum_mapDomain_index
      (h := fun (σ : B.model n ⟶ Y) a ↦ a • (G.map σ).f m t)
      (fun _ ↦ zero_smul k _) (fun _ _ _ ↦ add_smul _ _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun σ _ ↦ ?_
  dsimp only
  rw [map_smul, Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.comp_apply]

/-- The map `extend t` determined by elements `t ∈ Gₘ(Mₙ)` of the models, as a natural
transformation from the degree-`n` chains of `F` to the degree-`m` chains of `G`. -/
def extendNatTrans {m n : ℕ} (t : (G.obj (B.model n)).X m) :
    F ⋙ HomologicalComplex.eval _ _ n ⟶ G ⋙ HomologicalComplex.eval _ _ m where
  app X := ModuleCat.ofHom (B.extend t X)
  naturality _ _ f := by
    ext x
    exact B.extend_map t f x

/-- The component of `extendNatTrans t` at `X` is the map `extend t X`. -/
@[simp]
theorem extendNatTrans_app {m n : ℕ} (t : (G.obj (B.model n)).X m) (X : C) :
    (B.extendNatTrans t).app X = ModuleCat.ofHom (B.extend t X) :=
  (rfl)

/-- A natural map `φ : Fₙ ⟶ Gₘ` is the map determined, through `extend`, by its values `φ(uₙ)` on
the generators; in particular, it is determined by these values. -/
theorem eq_extend {m n : ℕ}
    (φ : F ⋙ HomologicalComplex.eval _ _ n ⟶ G ⋙ HomologicalComplex.eval _ _ m) (X : C)
    (x : (F.obj X).X n) : φ.app X x = B.extend (φ.app (B.model n) (B.gen n)) X x := by
  conv_lhs => rw [← B.sum_coord X n x]
  simp only [map_finsuppSum, map_smul, extend_apply]
  exact Finsupp.sum_congr fun σ _ ↦ congrArg _ <| φ.naturality_apply σ _

/-- The augmentation of the map determined by elements `t` of the models is the augmentation of
the source, when the augmentations are natural and each `t` has the augmentation of the
generator. -/
theorem augment_extend {εF : ∀ X : C, (F.obj X).X 0 →ₗ[k] k}
    {εG : ∀ X : C, (G.obj X).X 0 →ₗ[k] k}
    (hεF : ∀ {X Y : C} (f : X ⟶ Y) x, εF Y ((F.map f).f 0 x) = εF X x)
    (hεG : ∀ {X Y : C} (f : X ⟶ Y) x, εG Y ((G.map f).f 0 x) = εG X x)
    (t : (G.obj (B.model 0)).X 0)
    (ht : εG (B.model 0) t = εF (B.model 0) (B.gen 0)) (X : C)
    (x : (F.obj X).X 0) : εG X (B.extend t X x) = εF X x := by
  conv_rhs => rw [← B.sum_coord X 0 x]
  rw [extend_apply, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun σ _ ↦ ?_
  rw [map_smul, map_smul, hεF, hεG, ht]

/-- **The boundary of a map determined on the models**: if the boundary of `t` is the value
on the generator `uₙ` of a natural transformation `R`, then the boundary of the map determined by
the `t` is `R`. -/
theorem d_extend {m m' n : ℕ} (t : (G.obj (B.model n)).X m)
    (R : F ⋙ HomologicalComplex.eval _ _ n ⟶ G ⋙ HomologicalComplex.eval _ _ m')
    (ht : (G.obj (B.model n)).d m m' t = R.app (B.model n) (B.gen n)) (X : C)
    (x : (F.obj X).X n) : (G.obj X).d m m' (B.extend t X x) = R.app X x := by
  -- `R` is the map determined by the boundary of `t`
  rw [B.eq_extend R, ← ht, extend_apply, extend_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun σ _ ↦ ?_
  rw [map_smul, comm_apply]

/-- The boundary followed by the map determined by `t`, as a natural transformation, takes `x` to
`extend t (∂ x)`. -/
private theorem whiskerLeft_dNatTrans_comp_extendNatTrans_app_apply {m n : ℕ}
    (t : (G.obj (B.model n)).X m) (X : C) (x : (F.obj X).X (n + 1)) :
    (F.whiskerLeft (HomologicalComplex.dNatTrans _ _ (n + 1) n) ≫ B.extendNatTrans t).app X x =
      B.extend t X ((F.obj X).d (n + 1) n x) := by
  simp

/-- If the boundary of `t` is the image of the boundary of the generator under the map
determined by `t'`, then the boundary of the map determined by `t` is the map determined by `t'`
applied to the boundary. -/
private theorem d_extend_eq_extend_d {m n : ℕ}
    (t : (G.obj (B.model (n + 1))).X (m + 1))
    (t' : (G.obj (B.model n)).X m)
    (ht : (G.obj (B.model (n + 1))).d (m + 1) m t =
      B.extend t' (B.model (n + 1)) ((F.obj (B.model (n + 1))).d (n + 1) n (B.gen (n + 1))))
    (X : C) (x : (F.obj X).X (n + 1)) :
    (G.obj X).d (m + 1) m (B.extend t X x) = B.extend t' X ((F.obj X).d (n + 1) n x) := by
  rw [B.d_extend t
      (F.whiskerLeft (HomologicalComplex.dNatTrans _ _ (n + 1) n) ≫ B.extendNatTrans t')
      (ht.trans (B.whiskerLeft_dNatTrans_comp_extendNatTrans_app_apply _ _ _).symm),
    B.whiskerLeft_dNatTrans_comp_extendNatTrans_app_apply]

section ChainMap

variable {εF : ∀ X : C, (F.obj X).X 0 →ₗ[k] k} {εG : ∀ X : C, (G.obj X).X 0 →ₗ[k] k}
  (hG : IsAcyclicOn G B.model εG) (hεF : ∀ X x, εF X ((F.obj X).d 1 0 x) = 0)
  (t₀ : (G.obj (B.model 0)).X 0) (ht₀ : ∀ X x, εG X (B.extend t₀ X x) = εF X x)

/-- The elements of the models chosen degree by degree to define the components of the natural
chain map extending `B.extend t₀` through `ModelPresentation.extend`. -/
private def chainMapGen (t₀ : (G.obj (B.model 0)).X 0) :
    (n : ℕ) → (G.obj (B.model n)).X n
  | 0 => t₀
  | n + 1 => Function.invFun (fun b ↦ (G.obj (B.model (n + 1))).d (n + 1) n b)
      (B.extend (chainMapGen t₀ n) (B.model (n + 1))
        ((F.obj (B.model (n + 1))).d (n + 1) n (B.gen (n + 1))))

/-- In degree zero the chosen elements are the given ones. -/
private theorem chainMapGen_zero (t₀ : (G.obj (B.model 0)).X 0) :
    B.chainMapGen t₀ 0 = t₀ :=
  rfl

include hG hεF ht₀ in
/-- The boundary of the element chosen on a model of degree `n + 1` is the image of the boundary of
its generator under the map determined by the elements chosen in degree `n`. -/
private theorem d_chainMapGen (n : ℕ) :
    (G.obj (B.model (n + 1))).d (n + 1) n (B.chainMapGen t₀ (n + 1)) =
      B.extend (B.chainMapGen t₀ n) (B.model (n + 1))
        ((F.obj (B.model (n + 1))).d (n + 1) n (B.gen (n + 1))) := by
  induction n with
  | zero =>
    rw [chainMapGen.eq_2]
    refine Function.invFun_eq (hG.exists_d_eq_of_augment_eq_zero 1 _ ?_)
    rw [chainMapGen_zero, ht₀, hεF]
  | succ n ih =>
    rw [chainMapGen.eq_2]
    refine Function.invFun_eq (hG.exists_d_eq_of_d_eq_zero (n + 2) n _ ?_)
    rw [B.d_extend_eq_extend_d _ _ ih, d_comp_d_apply, map_zero]

include hG hεF ht₀ in
/-- The maps determined by the chosen elements commute with the boundaries. -/
private theorem d_extend_chainMapGen (n : ℕ) (X : C) (x : (F.obj X).X (n + 1)) :
    (G.obj X).d (n + 1) n (B.extend (B.chainMapGen t₀ (n + 1)) X x) =
      B.extend (B.chainMapGen t₀ n) X ((F.obj X).d (n + 1) n x) :=
  B.d_extend_eq_extend_d _ _ (B.d_chainMapGen hG hεF t₀ ht₀ n) X x

/-- **Existence of natural chain maps**: if `G` is acyclic on the models of `F` and the augmentation
of `F` vanishes on boundaries, the natural map `F₀ → G₀` determined by `t₀`, compatible with the
augmentations, extends to a natural chain map `F ⟶ G`. -/
@[no_expose]
def chainMap : F ⟶ G where
  app X := ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (B.extend (B.chainMapGen t₀ n) X))
    fun n ↦ by
      ext x
      exact B.d_extend_chainMapGen hG hεF t₀ ht₀ n X x
  naturality X Y f := by
    ext n x
    exact B.extend_map _ f x

/-- In degree zero the natural chain map is the map determined by `t₀`. -/
@[simp]
theorem chainMap_app_f_zero_apply (X : C) (x : (F.obj X).X 0) :
    ((B.chainMap hG hεF t₀ ht₀).app X).f 0 x = B.extend t₀ X x :=
  (rfl)

end ChainMap

section Homotopy

variable {εG : ∀ X : C, (G.obj X).X 0 →ₗ[k] k} (hG : IsAcyclicOn G B.model εG)
  (f g : F ⟶ G) (hfg : ∀ X x, εG X ((f.app X).f 0 x) = εG X ((g.app X).f 0 x))

/-- The elements of the models chosen degree by degree to define the components of the chain
homotopy between two natural chain maps through `ModelPresentation.extend`. -/
private def homotopyGen : (n : ℕ) → (G.obj (B.model n)).X (n + 1)
  | 0 => Function.invFun (fun b ↦ (G.obj (B.model 0)).d 1 0 b)
      ((f.app (B.model 0)).f 0 (B.gen 0) - (g.app (B.model 0)).f 0 (B.gen 0))
  | n + 1 => Function.invFun (fun b ↦ (G.obj (B.model (n + 1))).d (n + 2) (n + 1) b)
      ((f.app (B.model (n + 1))).f (n + 1) (B.gen (n + 1)) -
        (g.app (B.model (n + 1))).f (n + 1) (B.gen (n + 1)) -
        B.extend (homotopyGen n) (B.model (n + 1))
          ((F.obj (B.model (n + 1))).d (n + 1) n (B.gen (n + 1))))

/-- `f - g`, read in degree `n` as a natural transformation, takes `x` to
`(f.app X).f n x - (g.app X).f n x`. -/
private theorem whiskerRight_sub_eval_app_apply (n : ℕ) (X : C) (x : (F.obj X).X n) :
    (Functor.whiskerRight (f - g) (HomologicalComplex.eval _ _ n)).app X x =
      (f.app X).f n x - (g.app X).f n x := by
  simp

include hG hfg in
/-- The homotopy condition in degree zero. -/
private theorem d_extend_homotopyGen_zero (X : C) (x : (F.obj X).X 0) :
    (G.obj X).d 1 0 (B.extend (B.homotopyGen f g 0) X x) = (f.app X).f 0 x - (g.app X).f 0 x := by
  rw [← whiskerRight_sub_eval_app_apply f g]
  refine B.d_extend _ _ ?_ X x
  rw [whiskerRight_sub_eval_app_apply, homotopyGen.eq_1]
  refine Function.invFun_eq (hG.exists_d_eq_of_augment_eq_zero 0 _ ?_)
  simp [hfg]

/-- The natural transformation `x ↦ f x - g x - H (∂ x)` on the chains of degree `n + 1`, where `H`
is the map determined by the elements chosen in degree `n`: the boundaries prescribed for the
elements chosen in degree `n + 1` are its values on the generators. -/
private def homotopyTarget (n : ℕ) :
    F ⋙ HomologicalComplex.eval _ _ (n + 1) ⟶ G ⋙ HomologicalComplex.eval _ _ (n + 1) :=
  Functor.whiskerRight f (HomologicalComplex.eval _ _ (n + 1)) -
    Functor.whiskerRight g (HomologicalComplex.eval _ _ (n + 1)) -
    F.whiskerLeft (HomologicalComplex.dNatTrans _ _ (n + 1) n) ≫
      B.extendNatTrans (B.homotopyGen f g n)

private theorem homotopyTarget_app_apply (n : ℕ) (X : C) (x : (F.obj X).X (n + 1)) :
    (B.homotopyTarget f g n).app X x = (f.app X).f (n + 1) x - (g.app X).f (n + 1) x -
      B.extend (B.homotopyGen f g n) X ((F.obj X).d (n + 1) n x) := by
  simp [homotopyTarget]

include hG hfg in
/-- In positive degrees, the chosen elements have the prescribed boundaries. -/
private theorem d_homotopyGen_succ (n : ℕ) :
    (G.obj (B.model (n + 1))).d (n + 2) (n + 1) (B.homotopyGen f g (n + 1)) =
      (B.homotopyTarget f g n).app (B.model (n + 1)) (B.gen (n + 1)) := by
  induction n with
  | zero =>
    rw [homotopyGen.eq_2, homotopyTarget_app_apply]
    refine Function.invFun_eq (hG.exists_d_eq_of_d_eq_zero 1 0 _ ?_)
    rw [map_sub, map_sub, B.d_extend_homotopyGen_zero hG f g hfg,
      comm_apply, comm_apply, sub_self]
  | succ n ih =>
    rw [homotopyGen.eq_2, homotopyTarget_app_apply]
    refine Function.invFun_eq (hG.exists_d_eq_of_d_eq_zero (n + 2) (n + 1) _ ?_)
    rw [map_sub, map_sub, B.d_extend _ (B.homotopyTarget f g n) ih, homotopyTarget_app_apply,
      d_comp_d_apply, map_zero, sub_zero, comm_apply,
      comm_apply, sub_self]

include hG hfg in
/-- The homotopy condition in positive degrees. -/
private theorem d_extend_homotopyGen_succ (n : ℕ) (X : C) (x : (F.obj X).X (n + 1)) :
    (G.obj X).d (n + 2) (n + 1) (B.extend (B.homotopyGen f g (n + 1)) X x) = (f.app X).f (n + 1) x -
      (g.app X).f (n + 1) x - B.extend (B.homotopyGen f g n) X ((F.obj X).d (n + 1) n x) := by
  rw [B.d_extend _ (B.homotopyTarget f g n) (B.d_homotopyGen_succ hG f g hfg n),
    homotopyTarget_app_apply]

/-- The components of the chain homotopy: `Fᵢ(X) → Gⱼ(X)`, determined on the models when
`j = i + 1`, and zero otherwise. -/
private def homotopyHom (X : C) (i j : ℕ) : (F.obj X).X i ⟶ (G.obj X).X j :=
  if h : i + 1 = j then
    ModuleCat.ofHom (B.extend (B.homotopyGen f g i) X) ≫ eqToHom (by rw [h])
  else 0

private theorem homotopyHom_succ (X : C) (i : ℕ) :
    B.homotopyHom f g X i (i + 1) = ModuleCat.ofHom (B.extend (B.homotopyGen f g i) X) := by
  simp [homotopyHom]

/-- **Uniqueness up to homotopy of natural chain maps**: two natural chain maps `F ⟶ G` which
agree after augmentation in degree zero are chain homotopic, if `G` is acyclic on the models of
`F`. -/
@[no_expose]
def homotopy (X : C) : Homotopy (f.app X) (g.app X) where
  hom := B.homotopyHom f g X
  zero i j hij := by
    have : ¬ i + 1 = j := by simpa [ComplexShape.down_Rel] using hij
    simp only [homotopyHom, this, ↓reduceDIte]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, homotopyHom_succ,
        zero_add]
      ext x
      simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply,
        ModuleCat.hom_ofHom]
      rw [B.d_extend_homotopyGen_zero hG f g hfg, sub_add_cancel]
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, homotopyHom_succ,
        homotopyHom_succ]
      ext x
      simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.comp_apply,
        ModuleCat.hom_ofHom]
      rw [B.d_extend_homotopyGen_succ hG f g hfg]
      abel


include hG hfg in
/-- The acyclic-model homotopy is natural in every component. -/
theorem homotopy_naturality {X Y : C} (p : X ⟶ Y) (i j : ℕ) :
    (F.map p).f i ≫ (B.homotopy hG f g hfg Y).hom i j =
      (B.homotopy hG f g hfg X).hom i j ≫ (G.map p).f j := by
  by_cases h : i + 1 = j
  · subst j
    change _ ≫ B.homotopyHom f g Y i (i + 1) = B.homotopyHom f g X i (i + 1) ≫ _
    rw [homotopyHom_succ, homotopyHom_succ]
    ext x
    exact B.extend_map (B.homotopyGen f g i) p x
  · have hij : ¬ (ComplexShape.down ℕ).Rel j i := by
      simpa only [ComplexShape.down_Rel] using h
    rw [(B.homotopy hG f g hfg Y).zero i j hij, (B.homotopy hG f g hfg X).zero i j hij,
      Limits.comp_zero, Limits.zero_comp]

end Homotopy

end ModelPresentation

end CubicalComparison.AcyclicModels

end
