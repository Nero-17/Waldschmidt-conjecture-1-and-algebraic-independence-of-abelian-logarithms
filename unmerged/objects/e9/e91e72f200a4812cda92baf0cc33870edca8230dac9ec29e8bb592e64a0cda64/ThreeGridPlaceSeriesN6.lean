import Q484.Local.ReceivingTail
namespace Q484.ChartPhysical
open MvPolynomial
set_option maxHeartbeats 2400000

noncomputable def threeGridTruncN6 {K R : Type} [Field K] [CommRing R]
    (σ₁ : R →+* K) (D : R → R) (f : R) (t₀ : K) (H : ℕ) : K :=
  ∑ n ∈ Finset.range (H+1), σ₁ (D^[n] f) * (n.factorial : K)⁻¹ * t₀ ^ n

theorem threeGridPlaceSeriesN6 {F K E V ι R L : Type}
    [Field F] [Field K] [Field E] [Algebra F K] [CommRing R]
    [NontriviallyNormedField L] [CompleteSpace L]
    (σ : K →+* L) (u : F →+* E) (ρ : E →+* L)
    (Γ : V → E) (values : ι → K) (γ : K ≃ₐ[F] K)
    (P : MvPolynomial V (MvPolynomial ι F))
    (base : F →+* R) (coord : ι → R) (mark : V → R)
    (σ₁ : R →+* K) (D : R → R) (t₀ : K) (H : ℕ) (δ : ℝ)
    (ev : L → R →+* L)
    (ht : ‖σ t₀‖ < δ)
    (hb : ∀ a, ev (σ t₀) (base a) = ρ (u a))
    (hc : ∀ i, ev (σ t₀) (coord i) = σ (γ (values i)))
    (hm : ∀ v, ev (σ t₀) (mark v) = ρ (Γ v))
    (flow : ∀ f, HasFPowerSeriesOnBall (fun z => ev z f)
      (FormalMultilinearSeries.ofScalars L (fun n : ℕ =>
        σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹)) 0 (ENNReal.ofReal δ)) :
    let f := eval₂Hom (eval₂Hom base coord) mark P
    let b := fun n : ℕ => σ (σ₁ (D^[n] f)) * (n.factorial : L)⁻¹
    eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (γ (values i))))
      (fun v => ρ (Γ v)) P = ∑' n : ℕ, b n * σ t₀ ^ n ∧
    σ (threeGridTruncN6 σ₁ D f t₀ H) =
      ∑ n ∈ Finset.range (H+1), b n * σ t₀ ^ n := by
  intro f b
  have eq : (ev (σ t₀)).comp (eval₂Hom (eval₂Hom base coord) mark) =
      eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (γ (values i)))) (fun v => ρ (Γ v)) := by
    ext <;> simp [hb,hc,hm]
  constructor
  · rw [← eq]
    have inside : σ t₀ ∈ Metric.eball (0 : L) (ENNReal.ofReal δ) := by
      rw [Metric.mem_eball,edist_dist,dist_zero_right]
      exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg _).trans_lt ht)).mpr ht
    change ev (σ t₀) f = _
    simpa [b,FormalMultilinearSeries.ofScalars] using ((flow f).hasSum inside).tsum_eq.symm
  · simp only [threeGridTruncN6,b,map_sum,map_mul,map_inv₀,map_natCast,map_pow]
#print axioms threeGridPlaceSeriesN6
end Q484.ChartPhysical
