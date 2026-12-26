module

public import LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
public import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import all LeanFormalizations.InfinityCosmos.JointTetrahedronSpaces
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies

/-!
# Relative lifting of the two adjunction tetrahedra

For [A2 lifts §2, rule 1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
over the two triangles of *Elements* Definition 2.1.1, prescribe both target
families and any already lifted subfamily. Lift the first tetrahedron over
its horn, then the second over the full boundary containing the new 013 face.
Only the map on the endomorphisms at the counit object must lift against
all simplicial monomorphisms.
-/

public section

open CategoryTheory Limits MonoidalCategory SimplicialCategory SSet MorphismProperty
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe v u u'

namespace LeanFormalizations.Quasicategories.JointTetrahedron

noncomputable section

variable {Q R A B K L : SSet.{v}} {m : Q ⟶ R}

private theorem extend (hm : (monomorphisms SSet).rlp m)
    (i : A ⟶ B) [Mono i] (j : K ⟶ L) [Mono j]
    (u : B ⊗ K ⟶ Q) (a : A ⊗ L ⟶ Q) (w : B ⊗ L ⟶ R)
    (ha : i ▷ K ≫ u = A ◁ j ≫ a) (hu : u ≫ m = B ◁ j ≫ w) (hw : a ≫ m = i ▷ L ≫ w) :
    ∃ d : B ⊗ L ⟶ Q, B ◁ j ≫ d = u ∧ i ▷ L ≫ d = a ∧ d ≫ m = w := by
  let p := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  let x := p.isPushout.desc u a ha
  have hx : p.inl ≫ x = u := p.isPushout.inl_desc _ _ _
  have hy : p.inr ≫ x = a := p.isPushout.inr_desc _ _ _
  have s : CommSq x p.ι m w := by
    constructor
    apply p.isPushout.hom_ext
    · rw [← Category.assoc, hx, ← Category.assoc, p.inl_ι]; exact hu
    · rw [← Category.assoc, hy, ← Category.assoc, p.inr_ι]; exact hw
  have := hm p.ι (mono_pushoutProduct p)
  refine ⟨s.lift, ?_, ?_, s.fac_right⟩
  · have e : p.inl ≫ p.ι ≫ s.lift = u := by rw [s.fac_left, hx]
    rw [← Category.assoc, p.inl_ι] at e
    exact e
  · have e : p.inr ≫ p.ι ≫ s.lift = a := by rw [s.fac_left, hy]
    rw [← Category.assoc, p.inr_ι] at e
    exact e


variable {b : (∂Δ[2] : SSet) ⟶ Q} (s t : Side b)

local notation "h₃" => Subcomplex.ι (horn 3 2)
local notation "δ" => stdSimplex.δ (2 : Fin 4)
local notation "∂₃" => Subcomplex.ι (boundary 3)
local notation "d₃" => boundary.ι (2 : Fin 4)

private theorem fullBoundary (u : Δ[3] ⊗ L ⟶ Q)
    (hu : h₃ ▷ L ≫ u = fst _ _ ≫ s.diagram) :
    ∃ z : (∂Δ[3] : SSet) ⊗ L ⟶ Q,
      inclusion ▷ L ≫ z = fst _ _ ≫ t.diagram ∧ d₃ ▷ L ≫ z = δ ▷ L ≫ u := by
  apply (glue.map (tensorRight L)).exists_desc
  change rimInHorn ▷ L ≫ fst _ _ ≫ t.diagram = (boundary 2).ι ▷ L ≫ δ ▷ L ≫ u
  rw [← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, t.fixed,
    ← Category.assoc, ← comp_whiskerRight, ← rimInHorn_ι, comp_whiskerRight, Category.assoc, hu,
    ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst, Category.assoc, s.fixed]

private theorem boundary_ext {a c : (∂Δ[3] : SSet) ⊗ L ⟶ Q}
    (h : inclusion ▷ L ≫ a = inclusion ▷ L ≫ c) (h' : d₃ ▷ L ≫ a = d₃ ▷ L ≫ c) : a = c :=
  (glue.map (tensorRight L)).hom_ext h h'

private theorem incl : inclusion.{v} ≫ ∂₃ = h₃ := rfl


private theorem extend_second (hm : (monomorphisms SSet).rlp m)
    (j : K ⟶ L) [Mono j] (u : Δ[3] ⊗ L ⟶ Q)
    (hu : h₃ ▷ L ≫ u = fst _ _ ≫ s.diagram)
    (a : Δ[3] ⊗ K ⟶ Q) (ha : h₃ ▷ K ≫ a = fst _ _ ≫ t.diagram)
    (ea : δ ▷ K ≫ a = Δ[2] ◁ j ≫ δ ▷ L ≫ u)
    (w : Δ[3] ⊗ L ⟶ R) (hw : h₃ ▷ L ≫ w = fst _ _ ≫ t.diagram ≫ m)
    (ew : δ ▷ L ≫ w = δ ▷ L ≫ u ≫ m) (e : a ≫ m = Δ[3] ◁ j ≫ w) :
    ∃ z : Δ[3] ⊗ L ⟶ Q, Δ[3] ◁ j ≫ z = a ∧ h₃ ▷ L ≫ z = fst _ _ ≫ t.diagram ∧
      δ ▷ L ≫ z = δ ▷ L ≫ u ∧ z ≫ m = w := by
  obtain ⟨r, rh, rd⟩ := fullBoundary s t u hu
  have x : ∂₃ ▷ K ≫ a = (∂Δ[3] : SSet) ◁ j ≫ r := by
    apply boundary_ext
    · rw [← Category.assoc, ← comp_whiskerRight, incl, ha, ← whisker_exchange_assoc,
        rh, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, ea, ← whisker_exchange_assoc, rd]
  have y : r ≫ m = ∂₃ ▷ L ≫ w := by
    apply boundary_ext
    · rw [← Category.assoc, rh, Category.assoc, ← Category.assoc _ _ w, ← comp_whiskerRight,
        incl, hw]
    · rw [← Category.assoc, rd, Category.assoc, ← Category.assoc _ _ w, ← comp_whiskerRight,
        boundary.ι_ι, ew]
  obtain ⟨z, ha', hr, hw'⟩ := extend hm ∂₃ j a r w x e y
  refine ⟨z, ha', ?_, ?_, hw'⟩
  · rw [← rh, ← hr, ← Category.assoc, ← comp_whiskerRight, incl]
  · rw [← rd, ← hr, ← Category.assoc, ← comp_whiskerRight, boundary.ι_ι]


/-- Simultaneous relative extension on the ordinary diagrams. The target
pair may vary on all of L, including its common face. -/
theorem extend_diagrams (hm : (monomorphisms SSet).rlp m)
    (j : K ⟶ L) [Mono j] (a : diagrams s t K) (w : diagrams (s.post m) (t.post m) L)
    (e₁ : a.val.1 ≫ m = Δ[3] ◁ j ≫ w.val.1) (e₂ : a.val.2 ≫ m = Δ[3] ◁ j ≫ w.val.2) :
    ∃ z : diagrams s t L,
      Δ[3] ◁ j ≫ z.val.1 = a.val.1 ∧ Δ[3] ◁ j ≫ z.val.2 = a.val.2 ∧
      z.val.1 ≫ m = w.val.1 ∧ z.val.2 ≫ m = w.val.2 := by
  obtain ⟨u, ua, uh, uw⟩ := extend hm h₃ j a.val.1 (fst _ _ ≫ s.diagram) w.val.1
    (by rw [a.property.1, CartesianMonoidalCategory.whiskerLeft_fst_assoc]) e₁
    (by rw [Category.assoc, w.property.1]; rfl)
  obtain ⟨z, za, zh, zd, zw⟩ := extend_second s t hm j u uh a.val.2 a.property.2.1
    (by rw [whisker_exchange_assoc, ua, a.property.2.2]) w.val.2 w.property.2.1
    (by rw [uw, w.property.2.2]) e₂
  exact ⟨⟨(u, z), uh, zh, zd.symm⟩, ua, za, uw, zw⟩

variable [Q.Quasicategory] [R.Quasicategory]

/-- Strict lifting, with all prescribed faces retained, along a simplicial
trivial fibration of the receiving hom. -/
theorem rlp_jointMap (hm : (monomorphisms SSet).rlp m) :
    (monomorphisms SSet).rlp (jointMap s t m) := by
  intro K L j hj
  have : Mono j := hj
  constructor
  intro a w sq
  have e := congrArg (fun k ↦ (unpack (s.post m) (t.post m) k).val) sq.w
  rw [unpack_post, unpack_pre] at e
  obtain ⟨z, za, zb, zc, zd⟩ := extend_diagrams s t hm j (unpack s t a)
    (unpack (s.post m) (t.post m) w) (congrArg Prod.fst e) (congrArg Prod.snd e)
  obtain ⟨k, hk⟩ := (unpack_bijective s t).surjective z
  refine ⟨⟨k, ?_, ?_⟩⟩
  · apply (unpack_bijective s t).injective
    apply Subtype.ext
    rw [unpack_pre, hk]
    exact Prod.ext za zb
  · apply (unpack_bijective (s.post m) (t.post m)).injective
    apply Subtype.ext
    rw [unpack_post, hk]
    exact Prod.ext zc zd

private theorem rlp_of_diagrams (hm : (monomorphisms SSet).rlp m)
    {c : (∂Δ[2] : SSet) ⟶ R} (s' t' : Side c)
    (hs : s.diagram ≫ m = s'.diagram) (ht : t.diagram ≫ m = t'.diagram)
    (k : joint s t ⟶ joint s' t')
    (hk : (unpack s' t' k).val =
      ((unpack s t (𝟙 _)).val.1 ≫ m, (unpack s t (𝟙 _)).val.2 ≫ m)) :
    (monomorphisms SSet).rlp k := by
  have hc : c = b ≫ m := by rw [← s'.fixed, ← hs, ← Category.assoc, s.fixed]
  subst c
  have es : s' = s.post m := by cases s'; cases hs; rfl
  have et : t' = t.post m := by cases t'; cases ht; rfl
  subst s' t'
  rw [← unpack_post s t (𝟙 _) m, Category.id_comp] at hk
  have e := (unpack_bijective _ _).injective (Subtype.ext hk)
  rw [e]
  exact rlp_jointMap s t hm

end

end LeanFormalizations.Quasicategories.JointTetrahedron

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open HomotopyTwoCategory Quasicategories JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  {D : Type u'} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F
local notation "α'" => imageRight f g η ε α F
local notation "β'" => imageLeft f g η ε β F

variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom (F.obj Y) (F.obj Y))]

local notation "N" => imageTetrahedraMap f g η ε α β F

/-- Strict matching on both target tetrahedra extends relative to every
simplicial subset of parameters. -/
theorem rlp_imageTetrahedraMap (h : (monomorphisms SSet).rlp (F.map Y Y)) :
    (monomorphisms SSet).rlp N := by
  refine rlp_of_diagrams _ _ h _ _ (omega_image f g η ε α F) (tau_image f g η ε β F) N ?_
  have e := imageTetrahedraMap_diagrams f g η ε α β F (𝟙 _)
  rw [Category.id_comp] at e
  exact e

/-- Strict solution spaces over specified images, also for moving images.
For K = Δ[0] this says each strict fiber is trivial over the point. -/
theorem rlp_prescribedImage (h : (monomorphisms SSet).rlp (F.map Y Y))
    {K : SSet.{v}} (w : K ⟶ tetrahedra Ff Fg η' ε' α' β') :
    (monomorphisms SSet).rlp (pullback.snd N w) :=
  (monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rlp_imageTetrahedraMap f g η ε α β F h)

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
