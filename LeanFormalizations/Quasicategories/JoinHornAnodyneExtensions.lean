module

public import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
public import LeanFormalizations.Quasicategories.FibrationDuality
public import LeanFormalizations.Quasicategories.SimplicialJoinOpposite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Anodyne maps from joins with horns

The shifted horns give right-anodyne maps when the horn is the right
join factor. Simplicial opposite exchanges the factors and gives the
left-anodyne maps used in HTT Lemma 2.1.2.4.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Restriction of relative overcategories along any horn lifts against all
monomorphisms when the ambient map is a right fibration. -/
private theorem rlp_monomorphisms_leftJoinExtensionsRelativeComparison_horn_of_rightFibration
    {X Y : SSet.{u}} (q : X ⟶ Y) (hq : rightFibrations q) {n : ℕ} (i : Fin (n + 2))
    (p : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsRelativeComparison (SSet.horn (n + 1) i).ι p q) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  cases m with
  | zero =>
    let e := prefixPointJoinStdIso.{u} (n + 1)
    let v := (SSet.horn (n + 2) i.succ).ι ≫ e.inv
    have hlift : HasLiftingProperty v q := by
      have h := hq _ (rightHornInclusions.intro i.succ (Fin.succ_pos i))
      exact (HasLiftingProperty.iff_of_arrow_iso_left
        (Arrow.isoMk' v (SSet.horn (n + 2) i.succ).ι (Iso.refl _) e
          (by dsimp only [v]; simp)) q).2 h
    refine hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout _ _ p q
      (zeroBoundaryHornJoin_isPushout i).flip (v := v) ?_ ?_ hlift
    · dsimp only [v, e]
      rw [← Category.assoc, zeroBoundaryJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · dsimp only [v, e]
      rw [← Category.assoc, prefixPointJoinHornToHorn_ι, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
  | succ m =>
    let e := standardBoundaryHornJoinIso.{u} m n
    let ix := standardBoundaryHornJoinIndex (m := m) i
    let v := (SSet.horn (m + n + 3) ix).ι ≫ e.inv
    have hix : 0 < ix := by
      change 0 < (standardBoundaryHornJoinIndex (m := m) i).val
      rw [standardBoundaryHornJoinIndex_val]
      omega
    have hlift : HasLiftingProperty v q := by
      have h := hq _ (rightHornInclusions.intro ix hix)
      exact (HasLiftingProperty.iff_of_arrow_iso_left
        (Arrow.isoMk' v (SSet.horn (m + n + 3) ix).ι (Iso.refl _) e
          (by dsimp only [v]; simp)) q).2 h
    refine hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout _ _ p q
      (standardBoundaryHornJoin_isPushout (m := m) i) (v := v) ?_ ?_ hlift
    · dsimp only [v, e, ix]
      rw [← Category.assoc, standardBoundaryJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · dsimp only [v, e, ix]
      rw [← Category.assoc, standardHornJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]

/-- The actual joined pushout of a monomorphism and a horn in the right
factor has a right-anodyne map into the ambient join. -/
theorem rightAnodyneExtensions_of_isPushout_join_horn
    {A B Q : SSet.{u}} (j : A ⟶ B) [Mono j] {n : ℕ} (i : Fin (n + 2))
    {s : simplicialJoin A Δ[n + 1] ⟶ Q} {t : simplicialJoin B Λ[n + 1, i] ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ (SSet.horn (n + 1) i).ι))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Λ[n + 1, i] : SSet.{u}))) s t)
    {v : Q ⟶ simplicialJoin B Δ[n + 1]}
    (hs : s ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[n + 1] : SSet.{u})))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ (SSet.horn (n + 1) i).ι)) :
    rightAnodyneExtensions v := by
  intro X Y q hq
  exact hasLiftingProperty_of_leftJoinExtensionsRelativeComparison j _ q po hs ht
    (fun p ↦ rlp_monomorphisms_leftJoinExtensionsRelativeComparison_horn_of_rightFibration q hq i p j
      inferInstance)

private noncomputable def simplicialJoinOpIsoWithFirst {H D : SSet.{u}} (e : H.op ≅ D) (A : SSet.{u}) :
    (simplicialJoin H A).op ≅ simplicialJoin A.op D :=
  simplicialJoinOpIso H A ≪≫ simplicialJoinBifunctor.mapIso ((Iso.refl A.op).prod e)

private theorem simplicialJoinOpIsoWithFirst_naturality
    {H H' D D' A A' : SSet.{u}} (e : H.op ≅ D) (e' : H'.op ≅ D')
    (f : H ⟶ H') (g : A ⟶ A') (f' : D ⟶ D')
    (h : SSet.opFunctor.map f ≫ e'.hom = e.hom ≫ f') :
    SSet.opFunctor.map (simplicialJoinBifunctor.map (f ×ₘ g)) ≫
        (simplicialJoinOpIsoWithFirst e' A').hom =
      (simplicialJoinOpIsoWithFirst e A).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map g ×ₘ f') := by
  change _ ≫ ((simplicialJoinOpIso H' A').hom ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ e'.hom)) =
    ((simplicialJoinOpIso H A).hom ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ e.hom)) ≫ _
  rw [← Category.assoc, simplicialJoinOpIso_naturality, Category.assoc, Category.assoc]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg simplicialJoinBifunctor.map (Prod.ext (by simp) h)

/-- The actual joined pushout of a horn in the left factor and a monomorphism
has a left-anodyne map into the ambient join. -/
theorem leftAnodyneExtensions_of_isPushout_horn_join
    {A B Q : SSet.{u}} (j : A ⟶ B) [Mono j] {n : ℕ} (i : Fin (n + 2))
    {s : simplicialJoin Λ[n + 1, i] B ⟶ Q} {t : simplicialJoin Δ[n + 1] A ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 (Λ[n + 1, i] : SSet.{u}) ×ₘ j))
      (simplicialJoinBifunctor.map ((SSet.horn (n + 1) i).ι ×ₘ 𝟙 A)) s t)
    {v : Q ⟶ simplicialJoin Δ[n + 1] B}
    (hs : s ≫ v = simplicialJoinBifunctor.map ((SSet.horn (n + 1) i).ι ×ₘ 𝟙 B))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 (Δ[n + 1] : SSet.{u}) ×ₘ j)) :
    leftAnodyneExtensions v := by
  let F := SSet.opEquivalence.{u}.functor
  let : F.IsEquivalence := inferInstanceAs (SSet.opEquivalence.{u}.functor.IsEquivalence)
  let H : SSet.{u} := Λ[n + 1, i]
  let R : SSet.{u} := Λ[n + 1, i.rev]
  let D : SSet.{u} := Δ[n + 1]
  let h : H ⟶ D := (SSet.horn (n + 1) i).ι
  let r : R ⟶ D := (SSet.horn (n + 1) i.rev).ι
  let e := opHornIso.{u} (n + 1) i
  let eH : H.op ≅ R := Arrow.leftFunc.mapIso e
  let eD : D.op ≅ D := Arrow.rightFunc.mapIso e
  have he : F.map h ≫ eD.hom = eH.hom ≫ r := (Arrow.w e.hom).symm
  let eHA : F.obj (simplicialJoin H A) ≅ simplicialJoin A.op R :=
    simplicialJoinOpIsoWithFirst eH A
  let eHB : F.obj (simplicialJoin H B) ≅ simplicialJoin B.op R :=
    simplicialJoinOpIsoWithFirst eH B
  let eDA : F.obj (simplicialJoin D A) ≅ simplicialJoin A.op D :=
    simplicialJoinOpIsoWithFirst eD A
  let eDB : F.obj (simplicialJoin D B) ≅ simplicialJoin B.op D :=
    simplicialJoinOpIsoWithFirst eD B
  let s' := eDA.inv ≫ F.map t
  let t' := eHB.inv ≫ F.map s
  let v' := F.map v ≫ eDB.hom
  have hg (T : SSet.{u}) :
      F.map (simplicialJoinBifunctor.map (h ×ₘ 𝟙 T)) ≫
        (simplicialJoinOpIsoWithFirst eD T).hom =
      (simplicialJoinOpIsoWithFirst eH T).hom ≫
        simplicialJoinBifunctor.map (𝟙 T.op ×ₘ r) := by
    have hh := simplicialJoinOpIsoWithFirst_naturality eH eD h (𝟙 T) r he
    rw [SSet.opFunctor.map_id] at hh
    exact hh
  have hf {U V : SSet.{u}} (eU : U.op ≅ V) :
      F.map (simplicialJoinBifunctor.map (𝟙 U ×ₘ j)) ≫
        (simplicialJoinOpIsoWithFirst eU B).hom =
      (simplicialJoinOpIsoWithFirst eU A).hom ≫
        simplicialJoinBifunctor.map (F.map j ×ₘ 𝟙 V) := by
    apply simplicialJoinOpIsoWithFirst_naturality
    rw [SSet.opFunctor.map_id, Category.id_comp, Category.comp_id]
  have po' : IsPushout (simplicialJoinBifunctor.map (𝟙 A.op ×ₘ r))
      (simplicialJoinBifunctor.map (F.map j ×ₘ 𝟙 R)) s' t' := by
    refine (po.map F).flip.of_iso eHA eDA eHB (Iso.refl (F.obj Q)) (hg A) (hf eH) ?_ ?_
    · simp only [s', Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
    · simp only [t', Iso.refl_hom, Category.comp_id]
      exact (eHB.hom_inv_id_assoc _).symm
  have hs' : s' ≫ v' = simplicialJoinBifunctor.map (F.map j ×ₘ 𝟙 D) := by
    change (eDA.inv ≫ F.map t) ≫ (F.map v ≫ eDB.hom) = _
    rw [Category.assoc, ← F.map_comp_assoc, ht, hf eD]
    change eDA.inv ≫ eDA.hom ≫ _ = _
    exact eDA.inv_hom_id_assoc _
  have ht' : t' ≫ v' = simplicialJoinBifunctor.map (𝟙 B.op ×ₘ r) := by
    change (eHB.inv ≫ F.map s) ≫ (F.map v ≫ eDB.hom) = _
    rw [Category.assoc, ← F.map_comp_assoc, hs, hg B]
    change eHB.inv ≫ eHB.hom ≫ _ = _
    exact eHB.inv_hom_id_assoc _
  let : Mono (F.map j) := F.map_mono j
  have hv' := rightAnodyneExtensions_of_isPushout_join_horn (F.map j) i.rev po' hs' ht'
  apply (leftAnodyneExtensions_iff_op_rightAnodyneExtensions v).2
  intro X Y q hq
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk' (F.map v) v' (Iso.refl _) eDB (by simp [v'])) q).2 (hv' q hq)
end LeanFormalizations.Quasicategories
