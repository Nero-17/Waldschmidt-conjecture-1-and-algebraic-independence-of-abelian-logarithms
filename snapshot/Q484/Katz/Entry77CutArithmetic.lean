import Q484.Katz.Entry77CutUniform
import Q484.Katz.Entry77CutDen
namespace Q484.Katz
open Q484.CrystalFull Matrix Q484.JointCrystal Q484.Crystal Q484.Readout Q484.Criterion
variable {σ F K R : Type} [CommRing R] [Field F] [NumberField F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

theorem entry77CutArithmetic {φ : F →+* K} {A B : Polynomial F} {h : (A^3-27*B^2).eval 0 ≠ 0}
    {i : R →+* K} {ρ N : ℝ} {M : F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K}
    (frames : JetManyFrames (σ:=σ) φ A B h i ρ N M)
    (u : F) (hu : ‖φ u‖ < ρ) (hr' : ρ < 1) (e : PowerSeries R →+* K)
    (es : ∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s))
    (Bp : Matrix (Fin 2) (Fin 2) K) (eq : M u e = Bp) (hn : 0 ≤ N) (hb : Bp.det = 1) :
    let r := jetStandardBase (σ:=σ) φ A B h
    ∃ a : JetFrameData σ K (φ u), a.B = Bp ∧
      a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L ∧
      Bp⁻¹ * Bp = 1 ∧ jetEndpointMatrix (φ u) a.L a.conv = Bp⁻¹ ∧
      ∃ Z : ℕ → Matrix (Fin 2) (Fin 2) F, ∃ d : ℕ, 0 < d ∧
      (∀ n, (Z n).map φ = Matrix.of (entry77Cut a.L (φ u) n)) ∧
      (∀ n : ℕ, let den := d^n * (n.factorial*d^n*1)
        0 < den ∧ Real.log den ≤ n * Real.log ((n:ℝ)+2) +
          (Real.log d + Real.log d) * ((n:ℝ)+n) ∧
        ∀ j k, IsIntegral ℤ ((den:F)*Z n j k) ∧
          ∀ v : NumberField.FinitePlace F, v ((den:F)*Z n j k) ≤ 1) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, ∀ j k, ‖Bp⁻¹ j k - φ (Z n j k)‖ ≤ δ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (scale localM : ℝ), 0 ≤ scale → 0 ≤ localM →
      ∀ n : ℕ, ⌈C*(1+scale+localM)⌉₊ ≤ n →
      (∀ j k, ‖Bp⁻¹ j k - φ (Z (n+1) j k)‖ ≤ (2:ℝ)^(-40*scale-localM)) ∧
      ∀ (I J : Type) (k : ℕ) (w : Fin k → Col I J),
      ‖pureCoordinates k (Q484.JointCrystal.jetDirection I J K) w -
        pureCoordinates k (entry77PureCut I J Bp ((Z (n+1)).map φ)) w‖ ≤
        (2:ℝ)^(-40*scale-localM) := by
  intro r
  obtain ⟨a,ha,ode,inv,he,conv,C,hC,cut⟩ := entry77CutUniform frames u hu hr' e es Bp eq hn hb
  obtain ⟨d,hd,den⟩ := entry77CutDen (A:=A) (B:=B) (h:=h) a ode
  choose z hz hi using fun n => (den n).2.2
  let Z := fun n => Matrix.of (z n)
  have hm (n : ℕ) : (Z n).map φ = Matrix.of (entry77Cut a.L (φ u) n) := by
    ext j k
    exact hz n j k
  refine ⟨a,ha,ode,inv,he,Z,d,hd,hm,fun n => ⟨(den n).1,(den n).2.1,hi n⟩,?_,C,hC,?_⟩
  · intro δ hδ
    filter_upwards [conv δ hδ] with n hn'
    intro j k
    change ‖Bp⁻¹ j k - φ (z n j k)‖ ≤ δ
    rw [hz]
    exact hn' j k
  · intro s m hs hM n hcut
    have est := cut s m hs hM n hcut
    rw [hm]
    refine ⟨?_,est.2⟩
    intro j k
    change ‖Bp⁻¹ j k - φ (z (n+1) j k)‖ ≤ _
    rw [hz]
    exact est.1 j k

#print axioms entry77CutArithmetic
end Q484.Katz
