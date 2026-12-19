import Q484.CrystalFull.JetShiftLinear
import Q484.CrystalFull.JetShiftXSeries

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ K : Type*} [NormedField K] [Fintype σ]

noncomputable def jetShiftLine (a b : σ → K) (i : σ) : PowerSeries K :=
  PowerSeries.C (a i) + PowerSeries.C (b i) * PowerSeries.X

variable [IsUltrametricDist K]

theorem jetShiftSeries_polynomial_hasSum (f : MvPolynomial σ K)
    (P : MvPowerSeries σ K) (a b : σ → K)
    (hP : ∀ n, HasSum (fun D : ℕ => jetShiftLayer P a b D n)
      (PowerSeries.coeff n (jetShiftSeries P a b))) :
    (∀ n, HasSum (fun D : ℕ => jetShiftLayer (MvPolynomial.aeval X f * P) a b D n)
      (PowerSeries.coeff n (jetShiftSeries (MvPolynomial.aeval X f * P) a b))) ∧
    jetShiftSeries (MvPolynomial.aeval X f * P) a b =
      MvPolynomial.aeval (jetShiftLine a b) f * jetShiftSeries P a b := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C,MvPolynomial.aeval_C]
    exact ⟨jetShiftSeries_C_mul_hasSum c P a b hP,jetShiftSeries_C_mul c P a b⟩
  | add f g hf hg =>
    rw [map_add,map_add,add_mul,add_mul]
    refine ⟨jetShiftSeries_add_hasSum _ _ a b hf.1 hg.1,?_⟩
    rw [jetShiftSeries_add _ _ a b hf.1 hg.1,hf.2,hg.2]
  | mul_X f i hf =>
    rw [map_mul,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X,
      mul_comm _ (X i),mul_assoc,mul_comm _ (jetShiftLine a b i),mul_assoc]
    refine ⟨jetShiftSeries_X_mul_hasSum i _ a b hf.1,?_⟩
    rw [jetShiftSeries_X_mul i _ a b hf.1,hf.2]
    rfl

variable [CompleteSpace K]

theorem jetShiftSeries_polynomial_mul (f : MvPolynomial σ K)
    (P : MvPowerSeries σ K) (a b : σ → K) {q r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ d, ‖coeff d P‖ ≤ q*((d.degree:ℝ)+1)) :
    jetShiftSeries (MvPolynomial.aeval X f * P) a b =
      MvPolynomial.aeval (jetShiftLine a b) f * jetShiftSeries P a b :=
  (jetShiftSeries_polynomial_hasSum f P a b (jetShiftSeries_all P a b hr hr' ha hb hP)).2

end Q484.CrystalFull
