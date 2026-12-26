module

import LeanFormalizations.Quasicategories.RightAnodyneSaturation

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightAnodyneSaturationTests

open RightAnodyneInterval CoproductSwitch

universe u

private theorem horns (W : MorphismProperty SSet.{u}) (hW : StrictPrefixSaturated.{u} W)
    (h : rightHornInclusions ≤ W) (b : Bool) (n : ℕ) :
    W Λ[1, 1].ι ∧ W (box b n).ι :=
  ⟨h _ (rightHornInclusions.intro (n := 0) 1 (by decide)),
    rightAnodyne_isLeast.2 ⟨hW, h⟩ _ (endpoint_product b _)⟩

private theorem left :
    (sInf {W : MorphismProperty SSet.{u} | StrictPrefixSaturated.{u} W ∧ leftHornInclusions ≤ W})
      Λ[1, 0].ι := by
  rw [leftAnodyne_isLeast.csInf_eq]
  exact leftAnodyne_isLeast.1.2 _ (leftHornInclusions.intro (n := 0) 0 (by decide))

private theorem excluded :
    ¬ (sInf {W : MorphismProperty SSet.{0} | StrictPrefixSaturated.{0} W ∧ generators ≤ W})
      (SSet.stdSimplex.δ (1 : Fin 2)) := by
  rw [(least_saturated generators le_sup_right le_rfl).csInf_eq]
  exact fun h ↦ not_isRightCofinal_initialEndpoint (isRightCofinal_of_rightAnodyne h)

-- Constant zero on the finite stages, with a genuine jump to one at ω.
private def jump : WithTop ℕ ⥤ ℕ :=
  (show Monotone (fun i : WithTop ℕ ↦ if i = ⊤ then 1 else (0 : ℕ)) from by
    intro i j hij
    by_cases h : i = ⊤
    · simp [h, top_le_iff.mp (h ▸ hij : ⊤ ≤ j)]
    · simp [h]).functor

private def zeroPrefix (k : WithTop ℕ) :
    Cocone ((Set.principalSegIio k).monotone.functor ⋙ jump) where
  pt := 0
  ι := { app i := homOfLE (show (if i.val = ⊤ then 1 else (0 : ℕ)) ≤ 0 by
           simp [((show i.val < k from i.property).trans_le le_top).ne])
         naturality _ _ _ := Subsingleton.elim _ _ }

private def zeroColimit (k : WithTop ℕ) : IsColimit (zeroPrefix k) where
  desc _ := homOfLE (Nat.zero_le _)
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private theorem jump_not_continuous : ¬ jump.IsWellOrderContinuous := by
  intro h
  have t := jump.isColimitOfIsWellOrderContinuous ⊤ WithTop.isSuccLimit_top
  have bad := leOfHom (t.desc (zeroPrefix ⊤))
  change (if (⊤ : WithTop ℕ) = ⊤ then 1 else (0 : ℕ)) ≤ 0 at bad
  simp at bad

private theorem jump_lifts :
    (isomorphisms ℕ).llp (jump.map (homOfLE (bot_le : (⊥ : WithTop ℕ) ≤ ⊤))) := by
  let last : IsTerminal (⊤ : WithTop ℕ) :=
    IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top) (fun _ _ ↦ Subsingleton.elim _ _)
  apply StrictPrefixSaturated.llp_of_isColimit (isomorphisms ℕ) _ (colimitOfDiagramTerminal last jump)
  intro k _
  rw [prior_iff]
  refine ⟨zeroPrefix k, ⟨zeroColimit k⟩, homOfLE (Nat.zero_le _),
    ?_, fun _ ↦ Subsingleton.elim _ _⟩
  intro A B p hp
  have : IsIso p := hp
  infer_instance

end LeanFormalizations.Quasicategories.RightAnodyneSaturationTests
