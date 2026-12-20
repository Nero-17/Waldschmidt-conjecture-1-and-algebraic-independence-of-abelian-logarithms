import Q484.Katz.Entry77CutLinear
import Q484.Katz.Entry77PureCutPrice
namespace Q484.Katz
open Q484.CrystalFull Matrix Q484.JointCrystal Q484.Crystal Q484.Readout Q484.Criterion
variable {σ F K R : Type} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

theorem entry77CutUniform {φ : F →+* K} {A B : Polynomial F} {h : (A^3-27*B^2).eval 0 ≠ 0}
    {i : R →+* K} {ρ N : ℝ} {M : F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K}
    (frames : JetManyFrames (σ:=σ) φ A B h i ρ N M)
    (u : F) (hu : ‖φ u‖ < ρ) (hr' : ρ < 1) (e : PowerSeries R →+* K)
    (es : ∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s))
    (Bp : Matrix (Fin 2) (Fin 2) K) (eq : M u e = Bp) (hn : 0 ≤ N) (hb : Bp.det = 1) :
    let r := jetStandardBase (σ:=σ) φ A B h
    ∃ a : JetFrameData σ K (φ u), a.B = Bp ∧
      a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L ∧
      Bp⁻¹ * Bp = 1 ∧ jetEndpointMatrix (φ u) a.L a.conv = Bp⁻¹ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, ∀ j k, ‖Bp⁻¹ j k - entry77Cut a.L (φ u) n j k‖ ≤ δ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (scale localM : ℝ), 0 ≤ scale → 0 ≤ localM →
      ∀ n : ℕ, ⌈C*(1+scale+localM)⌉₊ ≤ n →
      (∀ j k, ‖Bp⁻¹ j k - entry77Cut a.L (φ u) (n+1) j k‖ ≤ (2:ℝ)^(-40*scale-localM)) ∧
      ∀ (I J : Type) (k : ℕ) (w : Fin k → Col I J),
      ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w -
        pureCoordinates k (entry77PureCut I J Bp (Matrix.of (entry77Cut a.L (φ u) (n+1)))) w‖ ≤
        (2:ℝ)^(-40*scale-localM) := by
  intro r
  obtain ⟨a,ha,ode,inv,he,conv,C,hC,cut⟩ := entry77CutLinear frames u hu hr' e es Bp eq hn
  obtain ⟨b,hb₀,price⟩ := entry77PureCut_price Bp hb
  refine ⟨a,ha,ode,inv,he,conv,C*(1+b),by positivity,?_⟩
  intro P D hp hd n order
  have h : ⌈C*(1+P+(D+b))⌉₊ ≤ n := by
    apply le_trans _ order
    apply Nat.ceil_mono
    rw [mul_assoc C]
    apply mul_le_mul_of_nonneg_left _ hC.le
    nlinarith [mul_nonneg hb₀ hp,mul_nonneg hb₀ hd]
  have est := cut P (D+b) hp (add_nonneg hd hb₀) n h
  refine ⟨fun j k => (est j k).trans ?_,price P D hp hd _ est⟩
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
#print axioms entry77CutUniform
end Q484.Katz
