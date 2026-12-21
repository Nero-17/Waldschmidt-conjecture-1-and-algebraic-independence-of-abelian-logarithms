import Q484.Crystal.ExceptionNeroSquareWitness
import Q484.Crystal.ExceptionLineChange

namespace Q484.Crystal
open Q484.JointCrystal MvPolynomial

private theorem neroHodgeMap {E L : Type} [Field E] [Field L]
    (τ : E →+* L) (w : E) (i : Fin 3) :
    τ.mapMatrix (neroSquareTrueMatrices w i) = neroSquareTrueMatrices (τ w) i := by
  ext a b
  change τ (neroSquareTrueMatrices w i a b) = _
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [neroSquareTrueMatrices, Matrix.smul_apply, smul_eq_mul, map_ofNat]

theorem exceptionNeroHodgeField {E L : Type} [Field E] [NumberField E] [Algebra E ℂ]
    [Field L] [CharZero L] (τ₀ : E →+* L) (Γ : Fin 3 × Fin 5 → L)
    (A : Fin 3 → Matrix (Fin 2) (Fin 2) E) (hA : ∀ i, (A i).det ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) L) (hX : X.det ≠ 0)
    (line : cmHodgeLine (algebraicClosure ℚ L) X)
    (w : E) (hw : w^2 = -3) (s : L)
    (compare : ∀ i, fiveShears (fun j => Γ (i,j)) * τ₀.mapMatrix (A i) =
      !![s,0;0,s⁻¹] * τ₀.mapMatrix (neroSquareTrueMatrices w i) * X) :
    letI : Algebra E L := τ₀.toAlgebra
    ∃ N : IntermediateField E L, NumberField N ∧
      ∃ (σ : N →ₐ[E] ℂ) (τ : N →+* L) (x y : N) (t : L),
      (∀ z, τ (algebraMap E N z) = τ₀ z) ∧
      (∀ i, ((algebraMap E N).mapMatrix (A i)).det ≠ 0) ∧
      (algebraMap E N w)^2 = -3 ∧ (x ≠ 0 ∨ y ≠ 0) ∧ t ≠ 0 ∧
      (∀ j, X j 0 = t * τ (![x,y] j)) ∧
      (∀ i, fiveShears (fun j => Γ (i,j)) * τ.mapMatrix ((algebraMap E N).mapMatrix (A i)) =
        !![s,0;0,s⁻¹] * τ.mapMatrix (neroSquareTrueMatrices (algebraMap E N w) i) * X) := by
  classical
  letI : Algebra E L := τ₀.toAlgebra
  obtain ⟨t,a,ht,ha⟩ := line
  let v := fun j => (a j : L)
  let S := Finset.univ.image v
  let N := IntermediateField.adjoin E (S : Set L)
  letI : FiniteDimensional E N := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (show z ∈ S from hz)
    exact (mem_algebraicClosure_iff.mp (a j).property).isIntegral.tower_top
  let b : Fin 2 → N := fun j => ⟨v j, IntermediateField.subset_adjoin E (S : Set L)
    (show v j ∈ S from Finset.mem_image_of_mem v (Finset.mem_univ j))⟩
  let τ : N →+* L := N.val.toRingHom
  have extτ (z : E) : τ (algebraMap E N z) = τ₀ z := rfl
  have col (j : Fin 2) : X j 0 = t * τ (![b 0,b 1] j) := by
    fin_cases j
    · exact ha 0
    · exact ha 1
  refine ⟨N, NumberField.of_module_finite E N, IsAlgClosed.lift, τ, b 0, b 1, t,
    extτ, ?_, ?_, ?_, ht, col, ?_⟩
  · intro i
    have hd := (map_ne_zero (algebraMap E N)).mpr (hA i)
    rw [Matrix.det_fin_two] at hd ⊢
    simp only [map_sub, map_mul] at hd
    exact hd
  · rw [← map_pow, hw, map_neg, map_ofNat]
  · by_contra! h
    have hx := col 0
    have hy := col 1
    simp [h.1,h.2] at hx hy
    exact hX (by simp [Matrix.det_fin_two,hx,hy])
  · intro i
    have e : τ.mapMatrix ((algebraMap E N).mapMatrix (A i)) = τ₀.mapMatrix (A i) := by
      ext r c
      exact extτ (A i r c)
    rw [e,compare,neroHodgeMap,neroHodgeMap,extτ]

#print axioms exceptionNeroHodgeField
end Q484.Crystal
