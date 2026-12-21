import Q484.CrystalFull.JetShiftGaugeFlow
import Q484.CrystalFull.JetShiftPolyDeriv

namespace Q484.CrystalFull
variable {σ K R : Type*} [NormedField K] [Fintype σ] [CommRing R]

noncomputable def jetShiftForm (c A B h₂ h₄ h₆ dc dA dB : R) : Matrix (Fin 2) (Fin 2) R :=
  let α := (-A^2*dA + 18*B*dB)*h₄
  let β := (-6*A*dB + 9*dA*B)*h₂
  !![α-β*c,β;(A^3-27*B^2)*dc+2*α*c-β*c^2-A*h₂*β*h₆,-α+β*c]

theorem jetShiftForm_linear (c A B h₂ h₄ h₆ dc dA dB : R) :
    jetShiftForm c A B h₂ h₄ h₆ dc dA dB =
      dc • jetShiftForm c A B h₂ h₄ h₆ 1 0 0 +
      dA • jetShiftForm c A B h₂ h₄ h₆ 0 1 0 +
      dB • jetShiftForm c A B h₂ h₄ h₆ 0 0 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [jetShiftForm] <;> ring

theorem jetShiftForm_sum (c A B h₂ h₄ h₆ : R) (w dc dA dB : σ → R) :
    (∑ i, w i • jetShiftForm c A B h₂ h₄ h₆ (dc i) (dA i) (dB i)) =
      jetShiftForm c A B h₂ h₄ h₆ (∑ i, w i * dc i) (∑ i, w i * dA i) (∑ i, w i * dB i) := by
  simp_rw [fun i => jetShiftForm_linear c A B h₂ h₄ h₆ (dc i) (dA i) (dB i)]
  simp only [smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul]
  exact (jetShiftForm_linear _ _ _ _ _ _ _ _ _).symm

theorem jetShiftForm_map {S : Type*} [CommRing S] (f : R →+* S) (c A B h₂ h₄ h₆ dc dA dB : R) :
    (jetShiftForm c A B h₂ h₄ h₆ dc dA dB).map f =
      jetShiftForm (f c) (f A) (f B) (f h₂) (f h₄) (f h₆) (f dc) (f dA) (f dB) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [jetShiftForm,map_ofNat]

open MvPolynomial
noncomputable def jetShiftNumerator (c A B : MvPolynomial σ K) (i : σ) :=
  jetShiftForm c A B (C (2:K)⁻¹) (C (4:K)⁻¹) (C (6:K)⁻¹)
    (pderiv i c) (pderiv i A) (pderiv i B)

theorem jetShiftNumerator_line (c A B : MvPolynomial σ K) (a b : σ → K) :
    let v := aeval (jetShiftLine a b)
    (∑ i, PowerSeries.C (b i) • (jetShiftNumerator c A B i).map v) =
      jetShiftForm (v c) (v A) (v B) (PowerSeries.C (2:K)⁻¹)
        (PowerSeries.C (4:K)⁻¹) (PowerSeries.C (6:K)⁻¹)
        (PowerSeries.derivative (v c)) (PowerSeries.derivative (v A)) (PowerSeries.derivative (v B)) := by
  intro v
  simp only [jetShiftLine_derivative, v]
  let w := fun i => PowerSeries.C (b i)
  refine Eq.trans ?_ (jetShiftForm_sum (v c) (v A) (v B) (PowerSeries.C (2:K)⁻¹)
    (PowerSeries.C (4:K)⁻¹) (PowerSeries.C (6:K)⁻¹)
    w (fun i => v (pderiv i c)) (fun i => v (pderiv i A)) (fun i => v (pderiv i B)))
  apply Finset.sum_congr rfl
  intro i _
  have h := jetShiftForm_map v.toRingHom c A B (C (2:K)⁻¹) (C (4:K)⁻¹) (C (6:K)⁻¹)
    (pderiv i c) (pderiv i A) (pderiv i B)
  have hc (z : K) : v.toRingHom (C z) = PowerSeries.C z := MvPolynomial.aeval_C _ _
  rw [hc,hc,hc] at h
  exact congrArg (fun M => w i • M) h

end Q484.CrystalFull
