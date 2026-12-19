import Q484.CrystalFull.JetHeightArch
import Q484.CrystalFull.JetHeightCentral
import Q484.CrystalFull.JetHeightSpecialize

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

/-- A common integral multiplier and simultaneous complex mass bounds for
the central transport. The same multiplier works at every embedding. -/
theorem centralTransport_joint {ι F : Type*} [Field F] [CharZero F]
    [Fintype (HorizontalCoordinates ι)]
    (A : Subring F) (Δ : Polynomial F)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (u : F) (b d r : ℕ) (hb : 0 < b) (hd : 0 < d) (hr : 0 < r)
    (hw : (r : F) * (Δ.eval 0)⁻¹ ∈ A)
    (h : ∀ i, C ((d : F)*u) * D (X i) ∈ jetIntegral _ A)
    (P : MvPolynomial (HorizontalCoordinates ι) F) (hp : C (b : F) * P ∈ jetIntegral _ A)
    (H k : ℕ) (hk : ∀ i, (D (X i)).totalDegree ≤ 1+k) :
    let N := P.totalDegree + H*k
    let den := r^N * (H.factorial*d^H*b)
    let Q := centralTransport Δ D P u H
    0 < den ∧ Q.totalDegree ≤ N ∧ C (den : F) * Q ∈ jetIntegral _ A ∧
      ∀ (φ : F →+* ℂ) (B : ℝ), 0 ≤ B →
        (∀ i, simplexMass (MvPolynomial.map φ (D (X i))) ≤ B) →
        simplexMass (MvPolynomial.map φ Q) ≤
          (((H : ℝ)+1) * (max 1 (‖φ u‖ *
            ((Fintype.card (HorizontalCoordinates ι) : ℝ)*B*(N : ℝ))))^H *
            simplexMass (MvPolynomial.map φ P)) * max 1 ‖φ (Δ.eval 0)⁻¹‖ ^ N := by
  let N := P.totalDegree + H*k
  have deg := transportPolynomial_degree D hk P u H
  refine ⟨Nat.mul_pos (pow_pos hr N)
    (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos H) (pow_pos hd H)) hb),
    (jetSpecialize_degree _ _).trans deg, ?_, ?_⟩
  · simpa only [Nat.cast_mul,Nat.cast_pow] using
      centralTransport_clear A Δ D u b d r hw h P hp H k hk
  · intro φ B hB hD
    exact (jetSpecialize_arch_bound φ (Δ.eval 0)⁻¹ _ N deg).trans
      (mul_le_mul_of_nonneg_right (transportPolynomial_arch_bound D φ P u H k hB hk hD)
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _))

end Q484.CrystalFull
