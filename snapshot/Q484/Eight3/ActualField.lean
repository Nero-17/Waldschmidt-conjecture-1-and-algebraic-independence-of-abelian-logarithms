import Q484.Signed.CMCommon

namespace Q484.Signed

variable {F L I : Type*} [Field F] [Field L] [Algebra F L]

private theorem cm_pull_unit (l m n : F) (hl : l ≠ 0) (hn : n ≠ 0) :
    IsUnit (!![l,m;0,n/l] : Matrix (Fin 2) (Fin 2) F) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  change IsUnit (l * (n / l) - m * 0)
  rw [mul_zero, sub_zero]
  exact (mul_ne_zero hl (div_ne_zero hn hl)).isUnit

/-- In the differential basis, cup-product scaling determines the second
diagonal entry. Naturality is obtained by applying contravariant comparison
to the two equal composites on the special fibre. -/
theorem cm_pull_of_special_fibre
    {E : Type*} {D : I → Type*}
    (φ : E → E) (ψ : ∀ i, D i → D i)
    (f g : ∀ i, D i → E)
    (red : ∀ i x, φ (f i x) = g i (ψ i x))
    (coh : ∀ i, (D i → E) → Matrix (Fin 2) (Fin 2) L)
    (T : Matrix (Fin 2) (Fin 2) L) (Y : I → Matrix (Fin 2) (Fin 2) L)
    (l m n : I → F) (σ : F ≃+* F)
    (hl : ∀ i, l i ≠ 0) (hn : ∀ i, n i ≠ 0)
    (left : ∀ i, coh i (φ ∘ f i) = coh i (f i) * T)
    (right : ∀ i, coh i (g i ∘ ψ i) = Y i * coh i (g i))
    (basis : ∀ i, coh i (f i) =
      (algebraMap F L).mapMatrix !![l i,m i;0,n i/l i])
    (conjugate : ∀ i, coh i (g i) =
      (algebraMap F L).mapMatrix !![σ (l i),σ (m i);0,σ (n i)/σ (l i)]) :
    ∀ i, ∃ A B : (Matrix (Fin 2) (Fin 2) F)ˣ,
      (algebraMap F L).mapMatrix A.val * T =
        Y i * (algebraMap F L).mapMatrix B.val := by
  intro i
  obtain ⟨A,hA⟩ := cm_pull_unit (l i) (m i) (n i) (hl i) (hn i)
  obtain ⟨B,hB⟩ := cm_pull_unit (σ (l i)) (σ (m i)) (σ (n i))
    (by simpa using hl i) (by simpa using hn i)
  refine ⟨A,B,?_⟩
  have eq : φ ∘ f i = g i ∘ ψ i := funext (red i)
  change (algebraMap F L).mapMatrix (↑A) * T =
    Y i * (algebraMap F L).mapMatrix (↑B)
  rw [hA,hB,← basis i,← conjugate i,← left i,← right i,eq]

end Q484.Signed
