import Q484.Katz.Entry77CutJet
import Q484.Local.Monomial
namespace Q484.Katz
open Q484.CrystalFull Matrix
variable {σ F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

theorem entry77Decay {ρ : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (n : ℕ) :
    (n:ℝ)*ρ^n ≤ 1/(1-ρ) := by
  have h : ((n:ℝ)*(1-ρ)+1)*ρ^n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ]
      have h := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (sq_nonneg (1-ρ))) (pow_nonneg hr.le n)
      linarith only [ih,h]
  apply (le_div_iff₀ (by linarith : 0 < 1-ρ)).mpr
  linarith only [h,pow_nonneg hr.le n]

theorem entry77CutPrecision {φ : F →+* K} {A B : Polynomial F} {h : (A^3-27*B^2).eval 0 ≠ 0}
    {i : R →+* K} {ρ N : ℝ} {M : F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K}
    (frames : JetManyFrames (σ:=σ) φ A B h i ρ N M)
    (u : F) (hu : ‖φ u‖ < ρ) (hr' : ρ < 1) (e : PowerSeries R →+* K)
    (es : ∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s))
    (Bp : Matrix (Fin 2) (Fin 2) K) (eq : M u e = Bp) (hn : 0 ≤ N) :
    let r := jetStandardBase (σ:=σ) φ A B h
    ∃ a : JetFrameData σ K (φ u), a.B = Bp ∧
      a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L ∧
      Bp⁻¹ * Bp = 1 ∧ jetEndpointMatrix (φ u) a.L a.conv = Bp⁻¹ ∧
      ∃ Q : ℝ, ∀ H c : ℝ, Q ≤ (2:ℝ)^H → 0 < c → ‖φ u‖ / ρ ≤ (2:ℝ)^(-c) →
      ∀ (scale localM : ℝ) (n : ℕ), ⌈(H + 40*scale + localM)/c⌉₊ ≤ n →
      ∀ j k, ‖Bp⁻¹ j k - entry77Cut a.L (φ u) (n+1) j k‖ ≤ (2:ℝ)^(-40*scale-localM) := by
  intro r
  obtain ⟨Q,D,fr⟩ := frames
  obtain ⟨a,_,ha,_,ode,hL,_⟩ := fr u hu e es (fun _ _ => 0) (fun _ _ => by simpa using hn)
  have hab := ha.trans eq
  have hi := a.inverse
  rw [hab] at hi
  have he := (Matrix.inv_eq_left_inv hi).symm
  have hr := (norm_nonneg _).trans_lt hu
  refine ⟨a,hab,ode,by rw [← he]; exact hi,he,|Q| * (1/(1-ρ)),?_⟩
  intro H c hH hc ratio scale localM n order j k
  rw [← he]
  have hs : Summable (jetEndpointTerm (φ u) (a.L j k)) := a.conv j k
  change ‖(∑' m, jetEndpointTerm (φ u) (a.L j k) m) -
    ∑ m ∈ Finset.range (n+1), jetEndpointTerm (φ u) (a.L j k) m‖ ≤ _
  rw [← hs.sum_add_tsum_nat_add (n+1),add_sub_cancel_left]
  apply IsUltrametricDist.norm_tsum_le_of_forall_le
  intro l
  let m := l+(n+1)
  have hm : 0 < m := by unfold m; omega
  have hb : H + 40*scale + localM ≤ c*(m:ℝ) := by
    rw [mul_comm c (m:ℝ)]
    exact (div_le_iff₀ hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (order.trans (show n ≤ m by unfold m; omega))))
  have h₁ : ‖PowerSeries.coeff m (a.L j k)‖ * ρ^m ≤ (2:ℝ)^H := by
    apply le_trans _ hH
    calc
      _ ≤ (|Q| * (m:ℝ))*ρ^m := mul_le_mul_of_nonneg_right
        ((hL j k m hm).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (entry77Decay hr hr' m) (abs_nonneg _)
  change ‖PowerSeries.coeff m (a.L j k) * (φ u)^m‖ ≤ _
  rw [norm_mul,norm_pow]
  calc
    _ = (‖PowerSeries.coeff m (a.L j k)‖ * ρ^m) * (‖φ u‖ / ρ)^m := by rw [div_pow]; field_simp
    _ ≤ (2:ℝ)^H * ((2:ℝ)^(-c))^m := mul_le_mul h₁
      (pow_le_pow_left₀ (by positivity) ratio _) (by positivity) (by positivity)
    _ = (2:ℝ)^(H+(-c)*(m:ℝ)) := by rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hb])
#print axioms entry77CutPrecision
end Q484.Katz



