import Q484.CrystalFull.JetStandardIntegral
import Q484.CrystalFull.JetLongSeries
import Q484.CrystalFull.JetManyMarked

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι τ F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]

set_option maxHeartbeats 2600000 in
theorem jetManyIntegral (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p q N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) :
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (z : ι × Fin 3 → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (a : ι → JetFrameData σ K (φ u))
    (mark : ∀ j, JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z (j,0)))
      (jetLongSeries i (z (j,1))) (jetLongSeries i (z (j,2))) (a j).c.val (r (c j)).B (r (c j)).α (r (c j)).β)
    (hc : ∀ j, (a j).c.val = (r (c j)).c)
    (hl : ∀ j, (a j).L.map PowerSeries.derivative = !![(r (c j)).α,(r (c j)).β;-(r (c j)).k,-(r (c j)).α] * (a j).L)
    (hL : ∀ j b k (n : ℕ), 0 < n → ‖PowerSeries.coeff n ((a j).L b k)‖ ≤ q*n)
    (hv : ∀ j t b, ‖((a j).B *ᵥ (a j).ξ t) b‖ ≤ N)
    (ht : ∀ j, jetInvariantAt (fun k => T (j,k)) (PowerSeries.constantCoeff (a j).c.val)
      (fun k => (a j).B *ᵥ (a j).ξ k))
    (hs : ∀ j, jetInvariantAt (fun k => S (j,k)) (jetAt (φ u) (a j).c) (a j).ξ)
    (t : ∀ j, i (PowerSeries.constantCoeff (z j))/12 = constantCoeff (T j))
    (s : ∀ j, e (z j)/12 = constantCoeff (S j)),
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r
  let M := max (max 1 ‖(24:K)⁻¹‖) (max ‖(12:K)⁻¹‖ (max 1 (q*ρ/(1-ρ))*N))
  have one : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have std (s : τ) := jetStandard_integral (σ := σ) φ (A s) (B s) (h s) i hi hr hr'.le
    (Δ s) (c₄ s) (hΔ s) (he s) (hc₄ s)
  obtain ⟨E,hE⟩ := jetManyMarked (τ:=σ) φ c A B h hr one hp
    (fun s j => jetSeries_pad ((std s).1 j) one)
    (fun s => jetSeries_pad (std s).2 ((le_max_right _ _).trans (le_max_left _ _)))
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,ev⟩ := jetLong_values i hi (φ u) (hu.trans hr')
  refine ⟨e,ex,es,?_⟩
  intro Ω G _ _ _ _ z J H d hj f T S a mark hc hl hL hv ht hs t s
  refine hE Ω G (fun j => jetLongSeries i (z j)) u hu J H d hj f T S a mark hc hl ?_ ?_ ht hs ?_ ?_
  · exact fun j => jetSeries_pad (jetLong_bound i hi hr hr'.le _)
      ((le_max_left _ _).trans (le_max_right _ _))
  · intro j t k
    have init (b l : Fin 2) : ‖PowerSeries.coeff 0 ((a j).L b l)‖ ≤ 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff]
      have hh : PowerSeries.constantCoeff ((a j).L b l) =
          (1 : Matrix (Fin 2) (Fin 2) K) b l := congrArg (fun M => M b l) (a j).init
      rw [hh,Matrix.one_apply]
      split <;> simp
    exact jetSeries_pad (jetMovingColumn_bound _ _ hr hr' init (hL j) (hv j t) k)
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro j
    rw [jetLong_constant,t]
  · intro j
    exact (ev _).trans (s j)

end Q484.CrystalFull
