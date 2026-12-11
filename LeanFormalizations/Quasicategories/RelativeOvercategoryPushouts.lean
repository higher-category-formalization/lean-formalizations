module

public import LeanFormalizations.Quasicategories.RelativeOvercategoryCommonBase

/-!
# Gluing relative overcategories over a fixed parameter

Restriction to the two pieces of a pushout of diagram shapes gives a
pullback square of relative overcategories over a common parameter.
Postcomposition commutes with the specified shape restrictions. The
pullback comparison keeps the chosen parameter through both
projections.

[HTT Proposition 2.4.1.7 proof](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L122-L133)
-/

public section

open CategoryTheory Limits SSet
open scoped CategoryTheory.Prod Simplicial

namespace LeanFormalizations.Quasicategories

universe v u

/-- Restriction with a specified identification of the restricted diagram
commutes with postcomposition and the corresponding identification. -/
theorem leftJoinExtensionsRestrictTo_postcomp {K L X Y : SSet.{u}}
    (k : K ⟶ L) {p : L ⟶ X} {r : K ⟶ X} (h : k ≫ p = r) (q : X ⟶ Y) :
    leftJoinExtensionsRestrictTo k h ≫ leftJoinExtensionsPostcomp r q =
      leftJoinExtensionsPostcomp p q ≫
        leftJoinExtensionsRestrictTo k ((Category.assoc k p q).symm.trans (congrArg (· ≫ q) h)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  apply Under.UnderMorphism.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [leftJoinExtensionsRestrictTo_app_right]
  change ((leftJoinExtensionsRestrictTo k h).app d a).right ≫ q =
    simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ k) ≫ a.right ≫ q
  rw [leftJoinExtensionsRestrictTo_app_right]
  let cone : simplicialJoin (SSet.stdSimplex.obj d.unop) L ⟶ X := a.right
  change (simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ cone) ≫ q =
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ cone ≫ q
  exact Category.assoc _ _ _


section

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

/-- Change a pullback diagram by a commuting square while retaining its
common parameter. -/
noncomputable def pullbackMapOverCommonParameter {X X' Y Y' U : C}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} {s : U ⟶ Y} {s' : U ⟶ Y'}
    (r : X ⟶ X') (t : Y ⟶ Y') (h : r ≫ a' = a ≫ t) (hs : s ≫ t = s') :
    pullback a s ⟶ pullback a' s' :=
  pullback.lift (pullback.fst a s ≫ r) (pullback.snd a s) (by
    rw [Category.assoc, h, ← Category.assoc, pullback.condition, Category.assoc, hs])

@[reassoc]
theorem pullbackMapOverCommonParameter_fst {X X' Y Y' U : C}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} {s : U ⟶ Y} {s' : U ⟶ Y'}
    (r : X ⟶ X') (t : Y ⟶ Y') (h : r ≫ a' = a ≫ t) (hs : s ≫ t = s') :
    pullbackMapOverCommonParameter r t h hs ≫ pullback.fst a' s' = pullback.fst a s ≫ r :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem pullbackMapOverCommonParameter_snd {X X' Y Y' U : C}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} {s : U ⟶ Y} {s' : U ⟶ Y'}
    (r : X ⟶ X') (t : Y ⟶ Y') (h : r ≫ a' = a ≫ t) (hs : s ≫ t = s') :
    pullbackMapOverCommonParameter r t h hs ≫ pullback.snd a' s' = pullback.snd a s :=
  pullback.lift_snd _ _ _

/-- Given two pullback squares with a compatible comparison, gluing after
pullback over a common parameter agrees with pulling back after gluing. -/
theorem isPullback_pairedPullbacksOverCommonParameter
    {P A B D P' A' B' D' U : C}
    {pA : P ⟶ A} {pB : P ⟶ B} {aD : A ⟶ D} {bD : B ⟶ D}
    {pA' : P' ⟶ A'} {pB' : P' ⟶ B'} {aD' : A' ⟶ D'} {bD' : B' ⟶ D'}
    (pb : IsPullback pA pB aD bD) (pb' : IsPullback pA' pB' aD' bD')
    {cP : P ⟶ P'} {cA : A ⟶ A'} {cB : B ⟶ B'} {cD : D ⟶ D'}
    {sP : U ⟶ P'} {sA : U ⟶ A'} {sB : U ⟶ B'} {sD : U ⟶ D'}
    (hPA : pA ≫ cA = cP ≫ pA') (hPB : pB ≫ cB = cP ≫ pB')
    (hAD : aD ≫ cD = cA ≫ aD') (hBD : bD ≫ cD = cB ≫ bD')
    (sPA : sP ≫ pA' = sA) (sPB : sP ≫ pB' = sB)
    (sAD : sA ≫ aD' = sD) (sBD : sB ≫ bD' = sD) :
    IsPullback (pullbackMapOverCommonParameter pA pA' hPA sPA)
      (pullbackMapOverCommonParameter pB pB' hPB sPB)
      (pullbackMapOverCommonParameter aD aD' hAD sAD)
      (pullbackMapOverCommonParameter bD bD' hBD sBD) := by
  let u := pullbackMapOverCommonParameter pA pA' hPA sPA
  let v := pullbackMapOverCommonParameter pB pB' hPB sPB
  let f := pullbackMapOverCommonParameter aD aD' hAD sAD
  let g := pullbackMapOverCommonParameter bD bD' hBD sBD
  have comm : u ≫ f = v ≫ g := by
    apply pullback.hom_ext
    · dsimp only [u, v, f, g]
      simp only [Category.assoc, pullbackMapOverCommonParameter_fst, pullbackMapOverCommonParameter_fst_assoc, pb.w]
    · dsimp only [u, v, f, g]
      simp only [Category.assoc, pullbackMapOverCommonParameter_snd]
  have hA (s : PullbackCone f g) :
      (s.fst ≫ pullback.fst cA sA) ≫ aD = (s.snd ≫ pullback.fst cB sB) ≫ bD := by
    have ht := congrArg (· ≫ pullback.fst cD sD) s.condition
    dsimp only [f, g] at ht
    simp only [Category.assoc, pullbackMapOverCommonParameter_fst] at ht ⊢
    exact ht
  have hU (s : PullbackCone f g) : s.fst ≫ pullback.snd cA sA = s.snd ≫ pullback.snd cB sB := by
    have ht := congrArg (· ≫ pullback.snd cD sD) s.condition
    dsimp only [f, g] at ht
    simpa only [Category.assoc, pullbackMapOverCommonParameter_snd] using ht
  let d (s : PullbackCone f g) := pb.lift (s.fst ≫ pullback.fst cA sA)
    (s.snd ≫ pullback.fst cB sB) (hA s)
  have hdA (s : PullbackCone f g) : d s ≫ pA = s.fst ≫ pullback.fst cA sA := pb.lift_fst _ _ _
  have hdB (s : PullbackCone f g) : d s ≫ pB = s.snd ≫ pullback.fst cB sB := pb.lift_snd _ _ _
  have hd (s : PullbackCone f g) : d s ≫ cP = (s.fst ≫ pullback.snd cA sA) ≫ sP := by
    apply pb'.hom_ext
    · rw [Category.assoc, ← hPA, ← Category.assoc, hdA, Category.assoc,
        pullback.condition, Category.assoc, sPA]
      exact (Category.assoc _ _ _).symm
    · rw [Category.assoc, ← hPB, ← Category.assoc, hdB, Category.assoc,
        pullback.condition, Category.assoc, sPB, hU s]
      exact (Category.assoc _ _ _).symm
  let l (s : PullbackCone f g) := pullback.lift (d s) (s.fst ≫ pullback.snd cA sA) (hd s)
  have lA (s : PullbackCone f g) : l s ≫ u = s.fst := by
    apply pullback.hom_ext
    · dsimp only [u]
      simp only [Category.assoc, pullbackMapOverCommonParameter_fst,
        pullback.lift_fst_assoc, l, hdA]
    · dsimp only [u]
      simp only [Category.assoc, pullbackMapOverCommonParameter_snd, pullback.lift_snd, l]
  have lB (s : PullbackCone f g) : l s ≫ v = s.snd := by
    apply pullback.hom_ext
    · dsimp only [v]
      simp only [Category.assoc, pullbackMapOverCommonParameter_fst,
        pullback.lift_fst_assoc, l, hdB]
    · dsimp only [v]
      simp only [Category.assoc, pullbackMapOverCommonParameter_snd, pullback.lift_snd, l, hU]
  refine IsPullback.of_isLimit' ⟨comm⟩ (PullbackCone.IsLimit.mk comm l lA lB ?_)
  intro s m h₁ h₂
  apply pullback.hom_ext
  · apply pb.hom_ext
    · have he := congrArg (· ≫ pullback.fst cA sA) h₁
      dsimp only [u] at he
      simp only [Category.assoc, pullbackMapOverCommonParameter_fst, pullback.lift_fst_assoc, l, hdA] at he ⊢
      exact he
    · have he := congrArg (· ≫ pullback.fst cB sB) h₂
      dsimp only [v] at he
      simp only [Category.assoc, pullbackMapOverCommonParameter_fst, pullback.lift_fst_assoc, l, hdB] at he ⊢
      exact he
  · have he := congrArg (· ≫ pullback.snd cA sA) h₁
    dsimp only [u] at he
    simp only [Category.assoc, pullbackMapOverCommonParameter_snd, pullback.lift_snd, l] at he ⊢
    exact he


end

private theorem postcomposeRestrictionCondition {K L X Y : SSet.{u}} (k : K ⟶ L)
    {p : L ⟶ X} {r : K ⟶ X} (h : k ≫ p = r) (q : X ⟶ Y) :
    k ≫ (p ≫ q) = r ≫ q :=
  (Category.assoc k p q).symm.trans (congrArg (· ≫ q) h)

/-- Relative overcategories taken over a common parameter send gluing of
the diagram shapes to an actual pullback of the restriction maps. -/
theorem isPullback_relativeOvercategoryRestrictions_of_isPushout
    {K L M P X Y U : SSet.{u}} {i : K ⟶ L} {j : K ⟶ M} {a : L ⟶ P} {b : M ⟶ P}
    (po : IsPushout i j a b) {σ : P ⟶ X} {σL : L ⟶ X} {σM : M ⟶ X} {σK : K ⟶ X}
    (ha : a ≫ σ = σL) (hb : b ≫ σ = σM) (hi : i ≫ σL = σK) (hj : j ≫ σM = σK)
    (q : X ⟶ Y) :
    let a' := leftJoinExtensionsRestrictTo a
      ((Category.assoc a σ q).symm.trans (congrArg (· ≫ q) ha))
    let b' := leftJoinExtensionsRestrictTo b
      ((Category.assoc b σ q).symm.trans (congrArg (· ≫ q) hb))
    let i' := leftJoinExtensionsRestrictTo i
      ((Category.assoc i σL q).symm.trans (congrArg (· ≫ q) hi))
    let j' := leftJoinExtensionsRestrictTo j
      ((Category.assoc j σM q).symm.trans (congrArg (· ≫ q) hj))
    ∀ (sP : U ⟶ leftJoinExtensions (σ ≫ q)) (sL : U ⟶ leftJoinExtensions (σL ≫ q))
      (sM : U ⟶ leftJoinExtensions (σM ≫ q)) (sK : U ⟶ leftJoinExtensions (σK ≫ q))
      (hPa : sP ≫ a' = sL) (hPb : sP ≫ b' = sM)
      (hLi : sL ≫ i' = sK) (hMj : sM ≫ j' = sK),
    IsPullback
      (pullbackMapOverCommonParameter (leftJoinExtensionsRestrictTo a ha) a'
        (leftJoinExtensionsRestrictTo_postcomp a ha q) hPa)
      (pullbackMapOverCommonParameter (leftJoinExtensionsRestrictTo b hb) b'
        (leftJoinExtensionsRestrictTo_postcomp b hb q) hPb)
      (pullbackMapOverCommonParameter (leftJoinExtensionsRestrictTo i hi) i'
        (leftJoinExtensionsRestrictTo_postcomp i hi q) hLi)
      (pullbackMapOverCommonParameter (leftJoinExtensionsRestrictTo j hj) j'
        (leftJoinExtensionsRestrictTo_postcomp j hj q) hMj) := by
  dsimp only
  intro sP sL sM sK hPa hPb hLi hMj
  exact isPullback_pairedPullbacksOverCommonParameter
    (isPullback_leftJoinExtensionsRestrictTo_of_isPushout po ha hb hi hj)
    (isPullback_leftJoinExtensionsRestrictTo_of_isPushout po
      (postcomposeRestrictionCondition a ha q) (postcomposeRestrictionCondition b hb q)
      (postcomposeRestrictionCondition i hi q) (postcomposeRestrictionCondition j hj q))
    (leftJoinExtensionsRestrictTo_postcomp a ha q) (leftJoinExtensionsRestrictTo_postcomp b hb q)
    (leftJoinExtensionsRestrictTo_postcomp i hi q) (leftJoinExtensionsRestrictTo_postcomp j hj q)
    hPa hPb hLi hMj


end LeanFormalizations.Quasicategories
