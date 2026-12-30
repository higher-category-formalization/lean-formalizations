module

import LeanFormalizations.Quasicategories.RightAnodyneOverTarget

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private def terminalHornEquiv : (Δ[0] : SSet.{u}) ≅ (Λ[1, 1] : SSet.{u}) := by
  have h : horn.{u} 1 (1 : Fin 2) = stdSimplex.face {(0 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn 0 1 (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨k, hk⟩
    fin_cases k
    · exact le_rfl
    · exact (hk rfl).elim
  exact stdSimplex.faceSingletonComplIso 0 ≪≫ Subcomplex.eqToIso h.symm

private theorem terminalHornEquiv_hom_ι :
    terminalHornEquiv.{u}.hom ≫ Λ[1, 1].ι = stdSimplex.δ (0 : Fin 2) := by
  dsimp only [terminalHornEquiv]
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom,
    Subcomplex.homOfLE_ι, stdSimplex.faceSingletonComplIso_hom_ι]

private theorem terminalEndpoint_rightAnodyne :
    rightAnodyneExtensions (stdSimplex.{u}.δ (0 : Fin 2)) := by
  rw [← terminalHornEquiv_hom_ι]
  intro X Y p hp
  have : HasLiftingProperty (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι p :=
    hp _ (rightHornInclusions.intro 1 (by decide))
  infer_instance

/-- The terminal endpoint extends every prescribed lift. -/
example {T : SSet.{u}} (p : T ⟶ Δ[1]) (hp : rightFibrations p)
    (a : (Δ[0] : SSet.{u}) ⟶ T) (ha : a ≫ p = stdSimplex.δ (0 : Fin 2)) :
    ∃ b : Δ[1] ⟶ T, stdSimplex.δ (0 : Fin 2) ≫ b = a ∧ b ≫ p = 𝟙 _ :=
  (rightAnodyneExtensions_iff_strictExtensionOverTarget _).1 terminalEndpoint_rightAnodyne
    p hp a ha

private abbrev initialEndpoint : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

/-- Every right horn contains the last vertex. In a lifting problem against the
initial endpoint the last vertex is sent to zero, so the whole simplex is constant. -/
private theorem initialEndpoint_rightFibration : rightFibrations initialEndpoint.{u} := by
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  let last : Fin (n + 2) := Fin.last (n + 1)
  let z : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm last
  have hz : z ∈ (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    refine ⟨0, hi.ne, ?_⟩
    rintro ⟨j, hj⟩
    change last = 0 at hj
    have h := congrArg Fin.val hj
    simp [last] at h
  let z' : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ := ⟨z, hz⟩
  have he := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) z'
  have hv := stdSimplex.map_objEquiv_op_apply (SSet.yonedaEquiv b) z
  rw [Equiv.symm_apply_apply] at hv
  have hlast : (SSet.yonedaEquiv b) last = 0 := by
    change (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      b.app (op ⦋0⦌) z at he
    rw [← hv] at he
    exact (congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) he).symm
  have hconst : b = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    change (SSet.yonedaEquiv b) j = 0
    have hj := stdSimplex.monotone_apply (SSet.yonedaEquiv b) (Fin.le_last j)
    change (SSet.yonedaEquiv b) j ≤ (SSet.yonedaEquiv b) last at hj
    rw [hlast] at hj
    exact le_antisymm hj (Fin.zero_le _)
  exact CommSq.HasLift.mk'
    { l := SSet.const (stdSimplex.obj₀Equiv.symm 0)
      fac_left := by
        apply SSet.hom_ext
        rintro ⟨⟨d⟩⟩
        apply ConcreteCategory.hom_ext
        intro x
        apply stdSimplex.ext
        intro j
        apply Fin.ext
        omega
      fac_right := by rw [initialEndpoint, SSet.comp_const, ← hconst] }

/-- The initial endpoint fails the strict test against the right fibration
given by the initial endpoint itself, even with the identity as the given lift. -/
example : ¬ rightAnodyneExtensions (stdSimplex.{u}.δ (1 : Fin 2)) := by
  rw [stdSimplex.δ_one_eq_const]
  intro h
  obtain ⟨b, _, hb⟩ := (rightAnodyneExtensions_iff_strictExtensionOverTarget _).1 h
    initialEndpoint initialEndpoint_rightFibration (𝟙 _) (Category.id_comp _)
  have he := ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  have h01 : (0 : Fin 2) = 1 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) he
  exact (by decide : (0 : Fin 2) ≠ 1) h01

end LeanFormalizations.Quasicategories
