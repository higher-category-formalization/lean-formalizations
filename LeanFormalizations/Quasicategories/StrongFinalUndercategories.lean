module

public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
public import LeanFormalizations.Quasicategories.RightMappingSpaceFinal
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity
public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.FinalVertexFilteredness

/-!
# Strong finality in simplicial undercategories

A right cone with a strongly final ambient apex is itself strongly final in
the actual simplicial undercategory. The proof lifts over a monomorphism
at the fixed apex and transports the lift through the actual join
associator and the two join adjunctions. No quasicategory hypothesis is
needed for this strong boundary-lifting statement.

This is the final-vertex input used in the proof of HTT Proposition 5.3.1.18
(2017 IAS edition, printed pp. 386–387). No coherent replacement
retraction or cofinality statement is included.
-/

public section

open CategoryTheory Opposite SimplexCategory
open scoped Simplicial CategoryTheory.Prod
open SSet

universe u
namespace LeanFormalizations.Quasicategories

/-- At a strong final vertex, an actual prescribed cone on a smaller
fixed diagram extends to a cone on the larger diagram. The old whole join
map, not merely the cone point, is preserved. -/
theorem exists_extend_rightCone_at_isFinal {A B N : SSet.{u}}
    (i : A ⟶ B) [Mono i] (p : B ⟶ N)
    {z : N _⦋0⦌} (hz : IsFinal N z)
    (q : simplicialJoin A Δ[0] ⟶ N)
    (hbase : simplicialJoinInl A Δ[0] ≫ q = i ≫ p)
    (hpt : simplicialJoinInr A Δ[0] ≫ q = SSet.const z) :
    ∃ q' : simplicialJoin B Δ[0] ⟶ N,
      simplicialJoinInl B Δ[0] ≫ q' = p ∧
      simplicialJoinInr B Δ[0] ≫ q' = SSet.const z ∧
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q' = q := by
  let D := (Δ[0] : SSet.{u})
  let pt : Under D := Under.mk (SSet.const z)
  let π := leftJoinExtensionsProjection pt.hom
  let L := simplicialJoinUnderRightAdjunction D
  let cone : (simplicialJoinUnderRight D).obj A ⟶ pt := Under.homMk q hpt
  let a := L.homEquiv A pt cone
  have ha : a ≫ π = i ≫ p :=
    (simplicialJoinUnderRight_homEquiv_projection cone).trans hbase
  have hLift : HasLiftingProperty i π := rlp_leftJoinExtensionsProjection_of_isFinal z hz i inferInstance
  let sq : CommSq a i π p := ⟨ha⟩
  let : sq.HasLift := hLift.sq_hasLift sq
  let cone' := (L.homEquiv B pt).symm sq.lift
  have hc' : L.homEquiv B pt cone' = sq.lift := (L.homEquiv B pt).apply_symm_apply _
  have hp : simplicialJoinInl B D ≫ cone'.right = p := by
    rw [← simplicialJoinUnderRight_homEquiv_projection cone', hc']
    exact sq.fac_right
  have hcone' : (simplicialJoinUnderRight D).map i ≫ cone' = cone := by
    apply (L.homEquiv A pt).injective
    rw [L.homEquiv_naturality_left, hc']
    exact sq.fac_left
  exact ⟨cone'.right, hp, Under.w cone', congrArg Under.Hom.right hcone'⟩


/-- Reassociation sends the actual right point inclusion to the composite
of the two right inclusions. -/
private theorem inr_comp_associator {A U D : SSet.{u}} :
    simplicialJoinInr (simplicialJoin A U) D ≫ (simplicialJoinAssociator A U D).hom =
      simplicialJoinInr U D ≫ simplicialJoinInr A (simplicialJoin U D) := by
  calc
    _ = (simplicialJoinInr U D ≫
          simplicialJoinBifunctor.map (simplicialJoinInr A U ×ₘ 𝟙 D)) ≫
          (simplicialJoinAssociator A U D).hom :=
      congrArg (· ≫ (simplicialJoinAssociator A U D).hom)
        (by rw [simplicialJoinInr_naturality, Category.id_comp])
    _ = _ := by rw [Category.assoc, simplicialJoinMapInr_comp_associator]

/-- A joined boundary over a specified fixed cone can be filled using an
ambient strong final vertex. This retains both the entire old joined map
and the entire fixed cone, not just their apexes. -/
private theorem exists_fill_join_associated_fixed_apex {A U V N : SSet.{u}}
    (m : U ⟶ V) [Mono m] {z : N _⦋0⦌} (hz : IsFinal N z)
    (f : simplicialJoin A (simplicialJoin U Δ[0]) ⟶ N)
    (g : simplicialJoin A V ⟶ N) (q : simplicialJoin A Δ[0] ⟶ N)
    (h₁ : simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInl U Δ[0]) ≫ f =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ m) ≫ g)
    (h₂ : simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr U Δ[0]) ≫ f = q)
    (hzq : simplicialJoinInr A Δ[0] ≫ q = SSet.const z) :
    ∃ F : simplicialJoin A (simplicialJoin V Δ[0]) ⟶ N,
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInl V Δ[0]) ≫ F = g ∧
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr V Δ[0]) ≫ F = q ∧
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinBifunctor.map (m ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ F = f := by
  let D := (Δ[0] : SSet.{u})
  let ea := simplicialJoinAssociator A U D
  let eb := simplicialJoinAssociator A V D
  let j := simplicialJoinBifunctor.map (𝟙 A ×ₘ m)
  have : Mono j := simplicialJoin_map_mono (𝟙 A) m
  have hbase : simplicialJoinInl (simplicialJoin A U) D ≫ (ea.hom ≫ f) = j ≫ g := by
    rw [← Category.assoc, simplicialJoinInl_comp_associator]
    exact h₁
  have hpt : simplicialJoinInr (simplicialJoin A U) D ≫ (ea.hom ≫ f) = SSet.const z := by
    rw [← Category.assoc, inr_comp_associator]
    calc
      _ = simplicialJoinInr A D ≫
          (simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr U D) ≫ f) := by
        rw [← Category.assoc, simplicialJoinInr_naturality]
      _ = SSet.const z := by rw [h₂, hzq]
  obtain ⟨Q, hQbase, _, hQold⟩ :=
    exists_extend_rightCone_at_isFinal j g hz (ea.hom ≫ f) hbase hpt
  let F := eb.inv ≫ Q
  have hFbase : simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInl V D) ≫ F = g := by
    rw [← simplicialJoinInl_comp_associator]
    simpa only [F, eb, Category.assoc, Iso.hom_inv_id_assoc] using hQbase
  have hFold : simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinBifunctor.map (m ×ₘ 𝟙 D)) ≫ F = f := by
    apply (cancel_epi ea.hom).1
    rw [← Category.assoc, ← simplicialJoinAssociator_naturality (𝟙 A) m (𝟙 D)]
    simpa only [F, eb, j, Category.assoc, Iso.hom_inv_id_assoc] using hQold
  have hcomp :
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr U D) ≫
        simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinBifunctor.map (m ×ₘ 𝟙 D)) =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr V D) := by
    rw [← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map (Prod.ext (Category.id_comp _)
      ((simplicialJoinInr_naturality m (𝟙 D)).trans (Category.id_comp _)))
  have hFpt : simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr V D) ≫ F = q := by
    rw [← hcomp, Category.assoc, hFold, h₂]
  exact ⟨F, hFbase, hFpt, hFold⟩



private noncomputable abbrev leftUncurry {A U N : SSet.{u}} (p : A ⟶ N)
    (f : U ⟶ joinExtensions p) :
    (simplicialJoinUnderLeft A).obj U ⟶ Under.mk p :=
  ((simplicialJoinUnderLeftAdjunction A).homEquiv U (Under.mk p)).symm f

private theorem leftUncurry_naturality {A U V N : SSet.{u}} (p : A ⟶ N)
    (m : U ⟶ V) (f : V ⟶ joinExtensions p) :
    (leftUncurry p (m ≫ f)).right =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ m) ≫ (leftUncurry p f).right := by
  let adj := simplicialJoinUnderLeftAdjunction A
  let f' : V ⟶ (joinExtensionsArrow A ⋙ Arrow.leftFunc).obj (Under.mk p) := f
  exact congrArg Under.Hom.right (adj.homEquiv_naturality_left_symm (Y := Under.mk p) m f')

private theorem leftUncurry_injective {A U N : SSet.{u}} (p : A ⟶ N)
    {f g : U ⟶ joinExtensions p} (h : (leftUncurry p f).right = (leftUncurry p g).right) :
    f = g :=
  ((simplicialJoinUnderLeftAdjunction A).homEquiv U (Under.mk p)).symm.injective
    (Under.UnderMorphism.ext h)

private theorem leftUncurry_const {A N : SSet.{u}} (p : A ⟶ N)
    (v : (joinExtensions p) _⦋0⦌) :
    (leftUncurry p (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)).right =
      (joinExtensionsSimplexEquiv p ⦋0⦌ v).val := by
  let D := (Δ[0] : SSet.{u})
  let k := (SSet.const v : D ⟶ joinExtensions p)
  let x : D _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let E := (simplicialJoinUnderLeftAdjunction A).homEquiv D (Under.mk p)
  let f := E.symm k
  have ht := simplicialJoinUnderLeft_homEquiv_app_right f (op ⦋0⦌) x
  change ((E f).app (op ⦋0⦌) x).right =
    simplicialJoinBifunctor.map (𝟙 A ×ₘ SSet.yonedaEquiv.symm x) ≫ f.right at ht
  have hE : E f = k := E.apply_symm_apply k
  rw [hE, stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm x) (𝟙 D)] at ht
  have hmap : simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 D) = 𝟙 (simplicialJoin A D) :=
    simplicialJoinBifunctor.map_id (A, D)
  have hEq :
      simplicialJoinBifunctor.map (𝟙 A ×ₘ 𝟙 D) ≫ (f.right : simplicialJoin A D ⟶ N) = f.right :=
    (congrArg (· ≫ (f.right : simplicialJoin A D ⟶ N)) hmap).trans (Category.id_comp _)
  have ht' : (k.app (op ⦋0⦌) x).right = f.right := ht.trans hEq
  have hv : k.app (op ⦋0⦌) x = v := by
    change (joinExtensions p).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
    rw [SimplexCategory.const_eq_id, op_id, (joinExtensions p).map_id]
    rfl
  exact ht'.symm.trans (congrArg Under.Hom.right hv)

set_option maxHeartbeats 850000 in
/-- A cone over a strong final ambient vertex is itself strongly final in
the actual simplicial undercategory, without any quasicategory hypothesis.
This is the last-vertex filling input for the relative replacement argument
in HTT 5.3.1.18, not an assertion that such a retraction already exists. -/
theorem isFinal_joinExtensions_of_isFinal_apex {A N : SSet.{u}} (p : A ⟶ N)
    (v : (joinExtensions p) _⦋0⦌) (hz : IsFinal N
      ((joinExtensionsProjection p).app (op ⦋0⦌) v)) :
    IsFinal (joinExtensions p) v := by
  let D := (Δ[0] : SSet.{u})
  let z := (joinExtensionsProjection p).app (op ⦋0⦌) v
  let P : Under D := Under.mk (SSet.const v)
  let R := simplicialJoinUnderRightAdjunction D
  let q := (joinExtensionsSimplexEquiv p ⦋0⦌ v).val
  have hq : simplicialJoinInr A D ≫ q = SSet.const z := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  apply (isFinal_iff_rlp_leftJoinExtensionsProjection v).2
  intro U V m hm
  let : Mono m := hm
  refine ⟨fun {a b} sq ↦ ?_⟩
  let aJ := (R.homEquiv U P).symm a
  have ha : R.homEquiv U P aJ = a := (R.homEquiv U P).apply_symm_apply a
  let aJr : simplicialJoin U D ⟶ joinExtensions p := aJ.right
  have hLeft : simplicialJoinInl U D ≫ aJr = m ≫ b := by
    have hA := simplicialJoinUnderRight_homEquiv_projection aJ
    change R.homEquiv U P aJ ≫ leftJoinExtensionsProjection (SSet.const v : D ⟶ _) = _ at hA
    rw [ha] at hA
    exact hA.symm.trans sq.w
  have hRight : simplicialJoinInr U D ≫ aJr = SSet.const v := Under.w aJ
  let F : simplicialJoin A (simplicialJoin U D) ⟶ N := (leftUncurry p aJr).right
  let G : simplicialJoin A V ⟶ N := (leftUncurry p b).right
  have h₁ :
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInl U D) ≫ F =
        simplicialJoinBifunctor.map (𝟙 A ×ₘ m) ≫ G :=
    (leftUncurry_naturality p _ aJr).symm.trans
      ((congrArg (fun t ↦ (leftUncurry p t).right) hLeft).trans (leftUncurry_naturality p m b))
  have h₂ :
      simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInr U D) ≫ F = q :=
    (leftUncurry_naturality p _ aJr).symm.trans
      ((congrArg (fun t ↦ (leftUncurry p t).right) hRight).trans (leftUncurry_const p v))
  obtain ⟨out, hbase, hfix, hsmall⟩ :=
    exists_fill_join_associated_fixed_apex (A := A) m hz F G q h₁ h₂ hq
  have hunder : simplicialJoinInl A (simplicialJoin V D) ≫ out = p := by
    calc
      _ = simplicialJoinInl A V ≫
          (simplicialJoinBifunctor.map (𝟙 A ×ₘ simplicialJoinInl V D) ≫ out) := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      _ = p := by rw [hbase]; exact Under.w (leftUncurry p b)
  let outJ : (simplicialJoinUnderLeft A).obj (simplicialJoin V D) ⟶ Under.mk p :=
    Under.homMk out hunder
  let L := simplicialJoinUnderLeftAdjunction A
  let H : simplicialJoin V D ⟶ joinExtensions p := L.homEquiv (simplicialJoin V D) (Under.mk p) outJ
  have hH : leftUncurry p H = outJ := (L.homEquiv _ _).symm_apply_apply _
  have hp : simplicialJoinInl V D ≫ H = b := by
    apply leftUncurry_injective p
    rw [leftUncurry_naturality, hH]
    exact hbase
  have hconst : simplicialJoinInr V D ≫ H = SSet.const v := by
    apply leftUncurry_injective p
    rw [leftUncurry_naturality, leftUncurry_const, hH]
    exact hfix
  have hold : simplicialJoinBifunctor.map (m ×ₘ 𝟙 D) ≫ H = aJr := by
    apply leftUncurry_injective p
    rw [leftUncurry_naturality, hH]
    exact hsmall
  let outR : (simplicialJoinUnderRight D).obj V ⟶ P := Under.homMk H hconst
  let result : V ⟶ leftJoinExtensions (SSet.const v : D ⟶ _) := R.homEquiv V P outR
  refine CommSq.HasLift.mk' ⟨result, ?_, ?_⟩
  · have hh : (simplicialJoinUnderRight D).map m ≫ outR = aJ :=
      Under.UnderMorphism.ext hold
    exact (R.homEquiv_naturality_left m outR).symm.trans ((congrArg (R.homEquiv U P) hh).trans ha)
  · exact (simplicialJoinUnderRight_homEquiv_projection outR).trans hp


/-- Nonconstant fixed diagram: the entire walking arrow embeds in itself
as the fixed diagram, and its cone over the last point has a strong
final vertex in the actual undercategory. -/
example : ∃ v : (joinExtensions (𝟙 (Δ[1] : SSet.{u}))) _⦋0⦌,
    (joinExtensionsProjection _).app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm (1 : Fin 2) ∧
    IsFinal (joinExtensions (𝟙 (Δ[1] : SSet.{u}))) v := by
  let p := 𝟙 (Δ[1] : SSet.{u})
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  have hz : IsFinal (Δ[1] : SSet.{u}) z := isFinal_stdSimplexOne_one
  obtain ⟨q, hbase, hpt⟩ := exists_rightCone_of_isFinal z hz p
  let v := (joinExtensionsSimplexEquiv p ⦋0⦌).symm ⟨q, hbase⟩
  have h : (joinExtensionsProjection p).app (op ⦋0⦌) v = z := by
    change SSet.yonedaEquiv (simplicialJoinInr (Δ[1] : SSet.{u}) Δ[0] ≫ q) = z
    rw [hpt, SSet.yonedaEquiv_const]
  exact ⟨v,h,isFinal_joinExtensions_of_isFinal_apex p v (h.symm ▸ hz)⟩

end LeanFormalizations.Quasicategories
