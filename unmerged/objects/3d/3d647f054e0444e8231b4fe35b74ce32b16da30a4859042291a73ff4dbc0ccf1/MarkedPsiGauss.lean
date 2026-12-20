import Q484.HeightFull.ChosenPsiJet
import Q484.HeightFull.JetReceiveValue
namespace Q484.HeightGrid
open Q484.Mixed Q484.Readout Q484.PositiveSection Q484.Crystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [Fintype A] {d : ℕ}

theorem markedPsiGauss (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : Fin d → A → MvPolynomial A K) (x : A → K) (q : MvPolynomial A K)
    (k : Fin d → ℕ) (J D E : ℕ) (G B r M : ℝ)
    (hk : (∑ i,k i) ≤ J) (hd : q.totalDegree ≤ D) (he : ∀ i j, (W i j).totalDegree ≤ E)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hw : ∀ i j m, ‖(W i j).coeff m‖ ≤ Real.exp G)
    (hx : ∀ i, ‖x i‖ ≤ Real.exp B)
    (hq : ∀ m, ‖q.coeff m‖ * r * Real.exp (D * B + J * (G + E * B + Real.log p)) ≤ M) :
    ‖chosenJetLinear W x k q‖ * r ≤ M := by
  by_cases hz : q = 0
  · simpa [hz] using hM
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image q.support (fun m => ‖q.coeff m‖)
    (support_nonempty.mpr hz)
  have hn := mem_support_iff.mp ha
  let t := (q.coeff a)⁻¹
  have hs : (t • q).totalDegree ≤ D := by
    rw [MvPolynomial.smul_eq_C_mul]
    exact (totalDegree_mul _ _).trans (by simpa using hd)
  have hq' (m) : ‖(t • q).coeff m‖ ≤ Real.exp 0 := by
    rw [MvPolynomial.smul_eq_C_mul,coeff_C_mul,norm_mul,Real.exp_zero]
    unfold t
    rw [norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn),mul_one]
    by_cases h : m ∈ q.support
    · exact hmax m h
    · rw [notMem_support_iff.mp h,norm_zero]; exact norm_nonneg _
  have hb : ‖chosenJetLinear W x k (t • q)‖ ≤
      Real.exp (0 + D * B + J * (G + E * B + Real.log p)) :=
    jetReceiveValue p (RingHom.id K) W (fun _ : Unit => t • q) x J D E 0 G B le_rfl hG hB
      (fun _ => hs) he (fun _ => hq') hw hx () k hk
  rw [map_smul,smul_eq_mul,norm_mul,zero_add] at hb
  unfold t at hb
  rw [norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hn)] at hb
  exact (mul_le_mul_of_nonneg_right hb hr).trans (by rw [mul_right_comm]; exact hq a)
#print axioms markedPsiGauss
end Q484.HeightGrid
