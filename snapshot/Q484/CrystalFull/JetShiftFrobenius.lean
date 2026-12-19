import Q484.CrystalFull.JetShiftComparison
import Q484.Crystal.TraceTransportEndpoints

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

set_option maxHeartbeats 1100000 in
theorem jetShiftFrobenius (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : Polynomial R) (hΔ : IsUnit (Δ.eval 0)) (he : (A^3-27*B^2).map φ = Δ.map i)
    (hc₄ : Polynomial.C (12:K) * A.map φ = c₄.map i)
    {τ : Type*} [Fintype τ]
    (q : ℕ) (hq : 1 < q)
    (M : τ → Matrix (Fin 2) (Fin 2) (MvPowerSeries τ K))
    (Frob : Matrix (Fin 2) (Fin 2) (MvPowerSeries τ K))
    (Ver : Matrix (Fin 2) (Fin 2) K)
    (prod : Ver * Frob.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hVer : ∀ i j, ‖Ver i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (integral : ∀ i j d, ‖coeff d (Frob i j)‖ ≤ 1)
    (hF : ∀ t : τ, Frob.map (pderiv t) =
      (((q : MvPowerSeries τ K) * X t^(q-1)) •
        (M t).map (expand (σ := τ) (R := K) q (by omega))) * Frob - Frob * M t)
    (a v : τ → K) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ t, ‖a t‖ ≤ s) (hv : ∀ t, ‖v t‖ ≤ 1)
    (b₂ : PowerSeries R)
    (c U V : MvPolynomial τ K)
    (sys : ∀ k, MvPolynomial.aeval (X : τ → MvPowerSeries τ K) (U^3-27*V^2) • M k =
      (jetShiftNumerator c U V k).map (MvPolynomial.aeval (X : τ → MvPowerSeries τ K)))
    (hc : MvPolynomial.aeval (jetShiftLine a v) c = jetLongSeries i b₂)
    (hU : MvPolynomial.aeval (jetShiftLine a v) U =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ))
    (hV : MvPolynomial.aeval (jetShiftLine a v) V =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ))
    (tr : ∀ k, (M k).trace = 0) :
    ∃ P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries τ K),
    P.map constantCoeff = 1 ∧ W.map constantCoeff = 1 ∧ P * W = 1 ∧ W * P = 1 ∧
    (∀ t, P.map (pderiv t) = M t * P) ∧
    (∀ t : τ → K, (∀ j, ‖t j‖ < 1) → (P.map (Q484.Crystal.traceTransportValue t)).det = 1 ∧
      P.map (Q484.Crystal.traceTransportValue t) * W.map (Q484.Crystal.traceTransportValue t) = 1) ∧
    let r := jetStandardBase (σ := σ) φ A B h
    ∃ E : ℕ, ∀ (u : F) (hu : ‖φ u‖ < ρ),
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (a₁ a₃ : PowerSeries R) (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (ξ : ι → σ → Fin 2 → K)
    (mark : ∀ j, let z := jetLongNumerator a₁ a₃ b₂ (x j) (y j) (b j); Nonempty (JetMarkedSection K Ω G (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) r.c r.B r.α r.β))
    (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let comparison := Q484.Crystal.traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (Q484.Crystal.traceTransportValue a) *
      (W.map (Q484.Crystal.traceTransportValue (a+φ u•v)) * Q484.Crystal.traceGauge (e b₂/12))
    let T := jetPointFamily (jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval 0)/2) (fun j k => comparison *ᵥ ξ j k)
    let S := jetPointFamily (jetLongAt e a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval u)/2) ξ
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  obtain ⟨P,W,init,iniw,pw,wp,ode,_,coef,ev⟩ :=
    Q484.Crystal.trace_transport_endpoints q hq M Frob Ver prod hVer bound integral tr hF
  refine ⟨P,W,init,iniw,pw,wp,ode,?_,?_⟩
  · intro t ht
    obtain ⟨r,hr,hr',htr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ j, ‖t j‖ ≤ r := by
      classical
      let S := insert 0 (Finset.univ.image fun j => ‖t j‖)
      have ne : S.Nonempty := Finset.insert_nonempty _ _
      refine ⟨S.max' ne,Finset.le_max' S 0 (Finset.mem_insert_self _ _),?_,?_⟩
      · have mem := S.max'_mem ne
        rcases Finset.mem_insert.mp mem with h0|hj
        · rw [h0]; exact zero_lt_one
        obtain ⟨j,_,heq⟩ := Finset.mem_image.mp hj
        rw [← heq]
        exact ht j
      · intro j
        exact Finset.le_max' S _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact ⟨(ev t r hr hr' htr).1,(ev t r hr hr' htr).2.1⟩
  have q1 : 1 ≤ (q:ℝ) := by exact_mod_cast hq.le
  refine jetShiftComparison (σ:=σ) (ι:=ι) (N:=N) φ A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
    P W a v q1 hs hs' ha hv (fun j k d => (coef j k d).1) (fun j k d => (coef j k d).2)
    (ev a s hs hs' ha).2.1 b₂ c U V ?_ hc hU hV ?_
  · intro k
    rw [ode,← smul_mul_assoc,sys]
  · intro u hu
    refine (ev _ (max s ‖φ u‖) (hs.trans (le_max_left _ _)) (max_lt hs' (hu.trans hr')) ?_).2.1
    intro j
    change ‖a j + φ u * v j‖ ≤ _
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le_max (ha j) (mul_le_of_le_one_right (norm_nonneg _) (hv j))

end Q484.CrystalFull
