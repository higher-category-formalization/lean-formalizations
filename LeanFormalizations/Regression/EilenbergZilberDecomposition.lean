import LeanFormalizations

open CategoryTheory Opposite MorphismProperty LeanFormalizations

namespace LeanFormalizations.Regression.EilenbergZilber

private theorem discrete_identity {D : Type} {a b : Discrete D} (f : a ⟶ b) :
    identities (Discrete D) f := by
  obtain rfl := IsDiscrete.eq_of_hom f
  rw [Subsingleton.elim f (𝟙 a)]
  exact (identities (Discrete D)).id_mem a

private def discreteDegrees : EilenbergZilber (Discrete ℕ) where
  positive := identities _
  negative := identities _
  degree := Discrete.as
  positive_wide := inferInstance
  negative_wide := inferInstance
  positive_iso := fun _ _ f _ ↦ discrete_identity f
  negative_iso := fun _ _ f _ ↦ discrete_identity f
  degree_iso e := Discrete.eq_of_hom e.hom
  positive_degree _ hf hne := (hne hf).elim
  negative_degree _ hf hne := (hne hf).elim
  factorization {a b} f := ⟨⟨a, 𝟙 a, f, Category.id_comp f, discrete_identity _, discrete_identity f⟩⟩
  factorization_unique P Q := by
    obtain ⟨b, f, g, _, _, _⟩ := P
    obtain ⟨c, f', g', _, _, _⟩ := Q
    obtain rfl := IsDiscrete.eq_of_hom f
    obtain rfl := IsDiscrete.eq_of_hom f'
    obtain rfl := Subsingleton.elim f f'
    obtain rfl := Subsingleton.elim g g'
    rfl
  negative_split f _ := by
    obtain rfl := IsDiscrete.eq_of_hom f
    exact .mk' ⟨𝟙 _, Subsingleton.elim _ _⟩
  negative_eq_of_same_sections _ _ _ := Subsingleton.elim _ _

-- The source's strict uniqueness determines the actual identity and the
-- original generator, including at an object of positive degree.
example (F : (Discrete ℕ)ᵒᵖ ⥤ Type) (x : F.obj (op (Discrete.mk 3))) :
    ∃! P : discreteDegrees.Decomposition F x,
      ∃ h : P.shape = Discrete.mk 3,
        P.degeneracy = eqToHom h.symm ∧
          EilenbergZilber.restrict F (eqToHom h.symm) P.generator = x := by
  obtain ⟨P, _, hu⟩ := discreteDegrees.existsUnique_decomposition F x
  have hp : ∃ h : P.shape = Discrete.mk 3,
      P.degeneracy = eqToHom h.symm ∧ EilenbergZilber.restrict F (eqToHom h.symm) P.generator = x := by
    let h := (IsDiscrete.eq_of_hom P.degeneracy).symm
    have eq : P.degeneracy = eqToHom h.symm := Subsingleton.elim _ _
    exact ⟨h, eq, eq ▸ P.restrict_eq⟩
  exact ⟨P, hp, fun Q _ ↦ hu Q trivial⟩

end LeanFormalizations.Regression.EilenbergZilber
