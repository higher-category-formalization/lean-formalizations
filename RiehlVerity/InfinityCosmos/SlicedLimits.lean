module

public import RiehlVerity.InfinityCosmos.SliceFunctorSpaces
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Connected limits over a base

[Riehl–Verity, Elements, Proposition 1.2.22(iii),(v)](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=38).
A single fibrant leg ensures that the ordinary connected limit is over the base
by an isofibration. Representables in the slice are fibers of ambient ones.

Uses Mathlib's [creation by the forgetful functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Constructions/Over/Connected.lean#L142-L155)
by Johan Commelin, Reid Barton and Bhavik Mehta (copyright (c) 2018 Johan Commelin)
and [creation via full faithfulness](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Creates.lean)
by Bhavik Mehta (copyright (c) 2020 Bhavik Mehta). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory MonoidalCategory Opposite

open CartesianMonoidalCategory (toUnit toUnit_unique)

universe v u w w'

namespace LeanFormalizations.InfinityCosmos.Slice

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {K : InfinityCosmos C} {B : C}

/-- The domain of an isofibration in the slice. -/
abbrev domain (K : InfinityCosmos C) (B : C) : K.Slice B ⥤ C :=
  toOver K B ⋙ Over.forget B

/-- Distinguished slice maps are detected by the underlying arrow of domains. -/
def fibrations (K : InfinityCosmos C) (B : C) : MorphismProperty (K.Slice B) :=
  fun _ _ f ↦ K.isofibrations f.left


private theorem natural {D : Type w} [Category.{v} D] [SimplicialCategory D]
    (U : EnrichedFunctor SSet.{v} D C) (p : D) {q r : D} (f : q ⟶ r)
    (g : U.obj q ⟶ U.obj r) (h : eHomEquiv SSet f ≫ U.map q r = eHomEquiv SSet g) :
    eHomWhiskerLeft SSet p f ≫ U.map p r =
      U.map p q ≫ eHomWhiskerLeft SSet (U.obj p) g := by
  unfold eHomWhiskerLeft
  rw [Category.assoc, Category.assoc, U.map_comp, ← h, rightUnitor_inv_naturality_assoc,
    whiskerLeft_comp_assoc, tensorHom_def, Category.assoc, whisker_exchange_assoc]

@[reassoc]
theorem map_forget (p : K.Slice B) {q r : K.Slice B} (f : q ⟶ r) :
    (eCoyoneda SSet.{v} p).map f ≫ (forget K B).map p r =
      (forget K B).map p q ≫ (eCoyoneda SSet.{v} p.left).map f.left :=
  natural (forget K B) p f f.left (point_forget f)

theorem forget_ext {p q : K.Slice B} {A : SSet.{v}} {s t : A ⟶ sHom p q}
    (h : s ≫ (forget K B).map p q = t ≫ (forget K B).map p q) : s = t :=
  (isPullback p q).hom_ext h (toUnit_unique _ _)

variable {J : Type w} [Category.{w'} J] (F : J ⥤ K.Slice B)

@[instance_reducible]
def createConnected [IsConnected J] [HasLimit (F ⋙ domain K B)] (j : J)
    (h : ∀ c : Cone (F ⋙ domain K B), IsLimit c → K.isofibrations (c.π.app j)) :
    CreatesLimit F (domain K B) := by
  letI : HasLimit ((F ⋙ toOver K B) ⋙ Over.forget B) :=
    inferInstanceAs (HasLimit (F ⋙ domain K B))
  letI : HasLimit (F ⋙ toOver K B) := hasLimit_of_created _ (Over.forget B)
  let c := limit.cone (F ⋙ toOver K B)
  have hc : K.isofibrations c.pt.hom := by
    erw [← Over.w (c.π.app j)]
    exact K.isofibration_comp (h _ (isLimitOfPreserves (Over.forget B)
      (limit.isLimit (F ⋙ toOver K B)))) (F.obj j).prop
  letI : CreatesLimit F (toOver K B) :=
    createsLimitOfFullyFaithfulOfIso (mk c.pt.hom hc) (Iso.refl _)
  exact compCreatesLimit (toOver K B) (Over.forget B)



/-- The representable action of a triangle is a base change of its ambient action. -/
theorem actionPullback (p : K.Slice B) {q r : K.Slice B} (f : q ⟶ r) :
    IsPullback ((forget K B).map p q) ((eCoyoneda SSet.{v} p).map f)
      ((eCoyoneda SSet.{v} p.left).map f.left) ((forget K B).map p r) := by
  apply IsPullback.of_bot _ (map_forget p f).symm (isPullback p r)
  erw [← Functor.map_comp, triangle f, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  exact isPullback p q

theorem representable (p : K.Slice B) {q r : K.Slice B} {f : q ⟶ r}
    (hf : fibrations K B f) :
    SSet.quasicategoryIsofibrations ((eCoyoneda SSet.{v} p).map f) :=
  SSet.quasicategoryIsofibrations.of_isPullback (actionPullback p f)
    (K.representable_isofibration p.left hf)


private def ambientCone (p : K.Slice B) (s : Cone (F ⋙ eCoyoneda SSet.{v} p)) :
    Cone ((F ⋙ domain K B) ⋙ eCoyoneda SSet.{v} p.left) where
  pt := s.pt
  π :=
    { app j := s.π.app j ≫ (forget K B).map p (F.obj j)
      naturality i j f := by
        erw [Functor.const_obj_map, Category.id_comp, Category.assoc]
        change _ = _ ≫ _ ≫ (eCoyoneda SSet.{v} p.left).map (F.map f).left
        erw [← map_forget p (F.map f), ← Category.assoc, s.w f]
        rfl }

private def sliceLimit {c : Cone F} (hc : IsLimit c) (j : J) (p : K.Slice B)
    [PreservesLimit F (domain K B)] [HasConicalLimit SSet.{v} (F ⋙ domain K B)] :
    IsLimit ((eCoyoneda SSet.{v} p).mapCone c) := by
  let L := isLimitOfPreserves (eCoyoneda SSet.{v} p.left)
    (isLimitOfPreserves (domain K B) hc)
  have lift (s : Cone (F ⋙ eCoyoneda SSet.{v} p)) :
      ∃ l : s.pt ⟶ sHom p c.pt, l ≫ (forget K B).map p c.pt =
        L.lift (ambientCone F p s) :=
    ⟨_, (actionPullback p (c.π.app j)).lift_fst _ (s.π.app j) (L.fac (ambientCone F p s) j)⟩
  choose l hl using lift
  refine ⟨l, ?_, ?_⟩
  · intro s i
    apply forget_ext (p := p) (q := F.obj i)
    erw [Functor.mapCone_π_app, Category.assoc, map_forget, ← Category.assoc, hl]
    exact L.fac _ i
  · intro s m hm
    apply forget_ext (p := p) (q := c.pt)
    erw [hl]
    apply L.hom_ext
    intro i
    erw [L.fac, Category.assoc]
    change m ≫ _ ≫ (eCoyoneda SSet.{v} p.left).map (c.π.app i).left = _
    erw [← map_forget p (c.π.app i), ← Category.assoc, hm i]
    rfl

private theorem conical (j : J) [CreatesLimit F (domain K B)]
    [HasConicalLimit SSet.{v} (F ⋙ domain K B)] : HasConicalLimit SSet.{v} F := by
  let : HasLimit F := hasLimit_of_created F (domain K B)
  refine { preservesLimit_eCoyoneda := fun p ↦ ?_ }
  exact preservesLimit_of_preserves_limit_cone (limit.isLimit F)
    (sliceLimit F (limit.isLimit F) j p)


section Pullbacks

variable {p q r : K.Slice B} (f : p ⟶ r) (g : q ⟶ r)

theorem ambientPullback (hf : fibrations K B f) :
    HasConicalLimit SSet.{v} (cospan f g ⋙ domain K B) := by
  let : HasConicalPullback SSet.{v} ((domain K B).map f) ((domain K B).map g) :=
    K.pullback f.left g.left hf
  exact HasConicalLimit.of_iso SSet.{v} (cospanCompIso (domain K B) f g).symm

/-- The domain functor creates pullbacks along slice isofibrations. -/
@[instance_reducible]
def createsPullback (hf : fibrations K B f) :
    CreatesLimit (cospan f g) (domain K B) := by
  letI := ambientPullback f g hf
  apply createConnected _ WalkingCospan.right
  intro c hc
  have h := (IsLimit.postcomposeHomEquiv (cospanCompIso (domain K B) f g) c).symm hc
  have e := K.isofibration_of_isPullback (IsPullback.of_isLimit h) hf
  change K.isofibrations (c.π.app WalkingCospan.right ≫ 𝟙 _) at e
  rwa [Category.comp_id] at e

theorem conicalPullback (hf : fibrations K B f) : HasConicalPullback SSet.{v} f g := by
  let := createsPullback f g hf
  let := ambientPullback f g hf
  exact conical _ WalkingCospan.right

theorem baseChange {x : K.Slice B} {a : x ⟶ p} {b : x ⟶ q}
    (h : IsPullback a b f g) (hf : fibrations K B f) : fibrations K B b := by
  let := createsPullback f g hf
  let := ambientPullback f g hf
  exact K.isofibration_of_isPullback (h.map (domain K B)) hf

end Pullbacks


section Towers

variable (D : ℕᵒᵖ ⥤ K.Slice B)
    (h : ∀ n, fibrations K B (D.map (homOfLE (Nat.le_succ n)).op))

include h

theorem ambientTower : HasConicalLimit SSet.{v} (D ⋙ domain K B) :=
  K.tower _ h

theorem legZero (c : Cone (D ⋙ domain K B)) (hc : IsLimit c) :
    K.isofibrations (c.π.app (op 0)) := by
  let := ambientTower D h
  rw [← hc.conePointUniqueUpToIso_hom_comp (limit.isLimit _) (op 0)]
  exact K.isofibration_comp (K.isofibration_of_isIso _) (K.isofibration_towerProjection _ h)

/-- The domain functor creates limits of countable isofibration towers. -/
@[instance_reducible]
def createsTower : CreatesLimit D (domain K B) := by
  letI := ambientTower D h
  exact createConnected D (op 0) (legZero D h)

theorem conicalTower : HasConicalLimit SSet.{v} D := by
  let := ambientTower D h
  let := createsTower D h
  exact conical D (op 0)

theorem towerProjection [HasLimit D] : fibrations K B (limit.π D (op 0)) := by
  let := ambientTower D h
  let := createsTower D h
  exact legZero D h _ (isLimitOfPreserves (domain K B) (limit.isLimit D))

end Towers

end

end LeanFormalizations.InfinityCosmos.Slice
