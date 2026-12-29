module

public import RiehlVerity.InfinityCosmos.SlicedLimits
public import RiehlVerity.InfinityCosmos.FiberedTerminal
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Products over a base

[Riehl–Verity, Elements, Proposition 1.2.22(iv)](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=38).
After applying an ambient representable, paste the fiber square with the
diagonal pullback. A cone in the slice gives a family over one common base
point, even for the empty family. Pasting also gives stability of fibrations.

Uses Mathlib's [preservation of products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Preserves/Shapes/Products.lean)
by Kim Morrison and Bhavik Mehta (copyright (c) 2020 Kim Morrison, Bhavik Mehta).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched Limits SimplicialCategory MonoidalCategory Opposite

open CartesianMonoidalCategory (toUnit toUnit_unique)

universe v u w w'

namespace LeanFormalizations.InfinityCosmos.Slice

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {K : InfinityCosmos C} {B : C}



theorem left_ext {x y : K.Slice B} {f g : x ⟶ y} (h : f.left = g.left) : f = g :=
  (domain K B).map_injective h

/-- The identity projection, terminal over the base. -/
def terminalIdentity (K : InfinityCosmos C) (B : C) : IsTerminal (identity K B) :=
  IsTerminal.ofUniqueHom toIdentity toIdentity_unique

theorem toTerminal {p t : K.Slice B} (ht : IsTerminal t) (f : p ⟶ t) :
    fibrations K B f := by
  let e := (terminalIdentity K B).uniqueUpToIso ht
  rw [ht.hom_ext f ((terminalIdentity K B).from p ≫ e.hom)]
  exact K.isofibration_comp p.prop (K.isofibration_of_isIso ((domain K B).map e.hom))

variable {J : Type v} (F : J → K.Slice B)

section

variable [HasProduct (fun j ↦ (F j).left)] [HasProduct (fun _ : J ↦ B)]

abbrev productMap := Limits.Pi.map (fun j ↦ (F j).projection)
abbrev diagonal (J : Type v) (B : C) [HasProduct (fun _ : J ↦ B)] :=
  Pi.lift (fun _ : J ↦ 𝟙 B)

theorem productFibration : K.isofibrations (productMap F) :=
  K.isofibration_piMap _ (fun j ↦ (F j).prop)

variable [HasPullback (productMap F) (diagonal J B)]

def family : K.Slice B :=
  mk (pullback.snd (productMap F) (diagonal J B))
    (K.isofibration_of_isPullback (IsPullback.of_hasPullback _ _) (productFibration F))

def leg (j : J) : family F ⟶ F j :=
  homMk (pullback.fst (productMap F) (diagonal J B) ≫ Pi.π _ j) (by
    have w := (IsPullback.of_hasPullback (productMap F) (diagonal J B)).w_assoc (Pi.π _ j)
    simp only [productMap, diagonal, Limits.Pi.map_π, Pi.lift_comp_π, Category.comp_id] at w
    exact (Category.assoc _ _ _).trans w)


private def assemble (s : Fan F) : s.pt ⟶ family F :=
  homMk (pullback.lift (Pi.lift (fun j ↦ (s.proj j).left)) s.pt.projection
    (show _ ≫ productMap F = _ ≫ diagonal J B by
      apply Pi.hom_ext
      intro j
      erw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π, Category.comp_id,
        Pi.lift_comp_π_assoc, triangle])) (pullback.lift_snd _ _ _)

private theorem assemble_leg (s : Fan F) (j : J) : assemble F s ≫ leg F j = s.proj j := by
  apply left_ext
  change (pullback.lift _ _ _ : _ ⟶ Limits.pullback (productMap F) (diagonal J B)) ≫
    pullback.fst _ _ ≫ Pi.π _ j = _
  erw [pullback.lift_fst_assoc, Pi.lift_comp_π]

private def familyLimit : IsLimit (Fan.mk (family F) (leg F)) := by
  refine Fan.IsLimit.mk _ (assemble F) (assemble_leg F) ?_
  intro s m hm
  apply left_ext
  apply pullback.hom_ext
  · apply Pi.hom_ext
    intro j
    erw [Category.assoc, Category.assoc]
    exact congrArg (fun a : s.pt ⟶ F j ↦ a.left) ((hm j).trans (assemble_leg F s j).symm)
  · exact (triangle m).trans (triangle (assemble F s)).symm


end

section

variable [HasConicalProduct SSet.{v} (fun j ↦ (F j).left)]
    [HasConicalProduct SSet.{v} (fun _ : J ↦ B)]
    [HasConicalPullback SSet.{v} (productMap F) (diagonal J B)]

private def mappedFamily (p : K.Slice B) :
    IsLimit ((eCoyoneda SSet.{v} p).mapCone (Fan.mk (family F) (leg F))) := by
  let U := eCoyoneda SSet.{v} p.left
  let A := productMap F
  let d := diagonal J B
  let P := (IsPullback.of_hasPullback A d).map U
  let L := Fan.isLimitMapConeEquiv U _ _ (isLimitOfPreserves U
    (productIsProduct (fun j ↦ (F j).left)))
  let R := Fan.isLimitMapConeEquiv U _ _ (isLimitOfPreserves U
    (productIsProduct (fun _ : J ↦ B)))
  let w := (isPullback p (family F)).paste_horiz P
  refine (Fan.isLimitMapConeEquiv _ _ _).symm ?_
  let Y := fun j ↦ sHom p (F j)
  let a := fun (s : Fan Y) j ↦ s.proj j ≫ (forget K B).map p (F j)
  let b := fun (s : Fan Y) ↦ Fan.IsLimit.lift L (a s)
  have hb (s : Fan Y) (j : J) :
      b s ≫ U.map (Pi.π (fun j ↦ (F j).left) j) = a s j :=
    Fan.IsLimit.fac L (a s) j
  have hw (s : Fan Y) : b s ≫ U.map A =
      toUnit s.pt ≫ eHomEquiv SSet p.projection ≫ U.map d := by
    apply Fan.IsLimit.hom_ext R
    intro j
    change _ ≫ U.map (Pi.π (fun _ : J ↦ B) j) = _ ≫ U.map (Pi.π (fun _ : J ↦ B) j)
    have hA : U.map A ≫ U.map (Pi.π (fun _ : J ↦ B) j) =
        U.map (Pi.π (fun j ↦ (F j).left) j) ≫ U.map (F j).projection :=
      (U.map_comp _ _).symm.trans ((congrArg U.map
        (Limits.Pi.map_π (fun j ↦ (F j).projection) j)).trans (U.map_comp _ _))
    have hd : U.map d ≫ U.map (Pi.π (fun _ : J ↦ B) j) = 𝟙 _ :=
      (U.map_comp _ _).symm.trans ((congrArg U.map
        (Pi.lift_comp_π (fun _ : J ↦ 𝟙 B) j)).trans (U.map_id _))
    erw [Category.assoc, hA, ← Category.assoc, hb, Category.assoc (toUnit _),
      Category.assoc (eHomEquiv SSet p.projection), hd, Category.comp_id]
    exact (Category.assoc _ _ _).trans (((isPullback p (F j)).w
      |> congrArg (s.proj j ≫ ·)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ eHomEquiv SSet p.projection) (toUnit_unique _ _))))
  let l := fun s ↦ w.lift (b s) (toUnit s.pt) (hw s)
  have coord {X : SSet.{v}} (m : X ⟶ sHom p (family F)) (j : J) :
      (m ≫ (eCoyoneda SSet.{v} p).map (leg F j)) ≫ (forget K B).map p (F j) =
        (m ≫ (forget K B).map p (family F) ≫ U.map (pullback.fst A d)) ≫
          U.map (Pi.π _ j) := by
    exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·)
      ((map_forget p (leg F j)).trans ((congrArg ((forget K B).map p (family F) ≫ ·)
        (U.map_comp (pullback.fst A d) (Pi.π _ j))).trans
          (Category.assoc _ _ _).symm))).trans (Category.assoc _ _ _).symm)
  refine Fan.IsLimit.mk _ l ?_ ?_
  · intro s j
    apply forget_ext (p := p) (q := F j)
    exact (coord (l s) j).trans ((congrArg (· ≫ U.map (Pi.π _ j))
      (w.lift_fst _ _ (hw s))).trans (hb s j))
  · intro s m hm
    apply w.hom_ext _ (toUnit_unique _ _)
    refine Eq.trans ?_ (w.lift_fst _ _ (hw s)).symm
    apply Fan.IsLimit.hom_ext L
    intro j
    exact (coord m j).symm.trans ((congrArg (· ≫ (forget K B).map p (F j))
      (hm j)).trans (hb s j).symm)


end

theorem conicalProduct : HasConicalProduct SSet.{v} F := by
  let : HasConicalLimitsOfShape (Discrete J) SSet.{v} C := K.products _
  let := K.pullback (productMap F) (diagonal J B) (productFibration F)
  let : HasProduct F := ⟨⟨_, familyLimit F⟩⟩
  refine { preservesLimit_eCoyoneda := fun p ↦ ?_ }
  exact preservesLimit_of_preserves_limit_cone (familyLimit F) (mappedFamily F p)

theorem conicalProducts (K : InfinityCosmos C) (B : C) :
    HasConicalProducts.{v} SSet.{v} (K.Slice B) where
  hasConicalLimitsOfShape J := by
    constructor
    intro G
    let := conicalProduct (G.obj ∘ Discrete.mk)
    exact HasConicalLimit.of_iso SSet.{v} Discrete.natIsoFunctor.symm

/-- Any chosen product in the slice has the diagonal pullback square. -/
theorem productPullback [HasProduct F] [HasProduct (fun j ↦ (F j).left)]
    [HasProduct (fun _ : J ↦ B)] :
    IsPullback (Pi.lift (fun j ↦ (Pi.π F j).left)) (∏ᶜ F).projection
      (productMap F) (diagonal J B) := by
  let := K.pullback (productMap F) (diagonal J B) (productFibration F)
  let c : LimitCone (Discrete.functor F) := ⟨_, familyLimit F⟩
  let e := (limit.isoLimitCone c).symm
  refine (IsPullback.of_hasPullback (productMap F) (diagonal J B)).of_iso
    ((domain K B).mapIso e) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
      (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id]
    apply Pi.hom_ext
    intro j
    erw [Category.assoc, Pi.lift_comp_π]
    exact congrArg (fun f : family F ⟶ F j ↦ f.left)
      (limit.isoLimitCone_inv_π c (Discrete.mk j)).symm
  · rw [Iso.refl_hom, Category.comp_id]
    exact (triangle e.hom).symm

theorem productClosure {G : J → K.Slice B} [HasProduct F] [HasProduct G]
    (f : ∀ j, F j ⟶ G j) (hf : ∀ j, fibrations K B (f j)) :
    fibrations K B (Limits.Pi.map f) := by
  let : HasConicalLimitsOfShape (Discrete J) SSet.{v} C := K.products _
  let u := Limits.Pi.map (fun j ↦ (f j).left)
  have hu : u ≫ productMap G = productMap F := by
    apply Pi.hom_ext
    intro j
    erw [Category.assoc, Limits.Pi.map_π, Limits.Pi.map_π_assoc, triangle, Limits.Pi.map_π]
  have w : Pi.lift (fun j ↦ (Pi.π F j).left) ≫ u =
      (Limits.Pi.map f).left ≫ Pi.lift (fun j ↦ (Pi.π G j).left) := by
    apply Pi.hom_ext
    intro j
    erw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc,
      Pi.lift_comp_π]
    exact congrArg (fun a : ∏ᶜ F ⟶ G j ↦ a.left) (Limits.Pi.map_π f j).symm
  refine K.isofibration_of_isPullback (IsPullback.of_bot ?_ w (productPullback G))
    (K.isofibration_piMap (fun j ↦ (f j).left) hf)
  erw [triangle (Limits.Pi.map f), hu]
  exact productPullback F

end

end LeanFormalizations.InfinityCosmos.Slice
