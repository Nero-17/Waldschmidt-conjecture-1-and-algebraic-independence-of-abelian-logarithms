import Q484.CrystalFull.JetTransportIntegral
import Q484.CrystalFull.JetHeightStandard
import Q484.CrystalFull.JetAtPoint

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K Ω G R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]

noncomputable def jetPointFamily (z : ι × Fin 3 → K) (c : ι → K)
    (v : ι → σ → Fin 2 → K) (j : ι × Fin 3) :=
  jetAtPoint (fun k => z (j.1,k)) (c j.1) (v j.1) j.2

set_option maxHeartbeats 1100000 in
theorem jetTransport_atPoint (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p q N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : Polynomial R) (hΔ : IsUnit (Δ.eval 0)) (he : (A^3-27*B^2).map φ = Δ.map i)
    (hc₄ : Polynomial.C (12:K) * A.map φ = c₄.map i) :
    let r := jetStandardBase (σ := σ) φ A B h
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (z : ι × Fin 3 → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (a : ι → JetFrameData σ K (φ u))
    (mark : ∀ j, Nonempty (JetMarkedSection K Ω G (jetLongSeries i (z (j,0)))
      (jetLongSeries i (z (j,1))) (jetLongSeries i (z (j,2))) r.c r.B r.α r.β))
    (hc : ∀ j, (a j).c.val = r.c)
    (hl : ∀ j, (a j).L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * (a j).L)
    (hL : ∀ j b k (n : ℕ), 0 < n → ‖PowerSeries.coeff n ((a j).L b k)‖ ≤ q*n)
    (hv : ∀ j t b, ‖((a j).B *ᵥ (a j).ξ t) b‖ ≤ N),
    let T := jetPointFamily (fun j => i (PowerSeries.constantCoeff (z j))/12)
      (fun j => PowerSeries.constantCoeff (a j).c.val) (fun j k => (a j).B *ᵥ (a j).ξ k)
    let S := jetPointFamily (fun j => e (z j)/12)
      (fun j => jetAt (φ u) (a j).c) (fun j => (a j).ξ)
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r
  obtain ⟨E,hE⟩ := jetTransport_integral (σ:=σ) (ι:=ι) (q:=q) (N:=N) φ A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,bound⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
  intro Ω G _ _ _ _ z J H d hj f a mark hc hl hL hv T S
  refine bound Ω G z J H d hj f T S a ?_ hc hl hL hv ?_ ?_ ?_ ?_
  · intro j
    rw [hc j]
    exact Classical.choice (mark j)
  · intro j
    exact (jetAtPoint_spec (σ:=σ) (K:=K) _ _ _).2
  · intro j
    exact (jetAtPoint_spec (σ:=σ) (K:=K) _ _ _).2
  · rintro ⟨j,k⟩
    exact ((jetAtPoint_spec (fun l => i (PowerSeries.constantCoeff (z (j,l)))/12)
      (PowerSeries.constantCoeff (a j).c.val) (fun t => (a j).B *ᵥ (a j).ξ t)).1 k).symm
  · rintro ⟨j,k⟩
    exact ((jetAtPoint_spec (fun l => e (z (j,l))/12)
      (jetAt (φ u) (a j).c) (a j).ξ).1 k).symm

end Q484.CrystalFull
