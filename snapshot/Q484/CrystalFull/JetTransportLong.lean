import Q484.CrystalFull.JetTransportAtPoint
import Q484.CrystalFull.JetStandardAt

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K Ω G R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]

noncomputable def jetLongAt (e : PowerSeries R →+* K)
    (a₁ a₃ b₂ : PowerSeries R) (x y d : ι → PowerSeries R) (j : ι × Fin 3) : K :=
  ![e (x j.1)+e b₂/12, 2*e (y j.1)+e a₁*e (x j.1)+e a₃, e (d j.1)+e a₁/2] j.2

set_option maxHeartbeats 1100000 in
theorem jetTransport_long (φ : F →+* K) (A B : Polynomial F)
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
    (a₁ a₃ b₂ : PowerSeries R) (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (a : ι → JetFrameData σ K (φ u))
    (mark : ∀ j, let z := jetLongNumerator a₁ a₃ b₂ (x j) (y j) (b j); Nonempty (JetMarkedSection K Ω G (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) r.c r.B r.α r.β))
    (hc : ∀ j, (a j).c.val = r.c)
    (hl : ∀ j, (a j).L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * (a j).L)
    (hL : ∀ j b k (n : ℕ), 0 < n → ‖PowerSeries.coeff n ((a j).L b k)‖ ≤ q*n)
    (hv : ∀ j t b, ‖((a j).B *ᵥ (a j).ξ t) b‖ ≤ N),
    let T := jetPointFamily (jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval 0)/2) (fun j k => (a j).B *ᵥ (a j).ξ k)
    let S := jetPointFamily (jetLongAt e a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval u)/2) (fun j => (a j).ξ)
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r
  obtain ⟨E,hE⟩ := jetTransport_atPoint (σ:=σ) (ι:=ι) (q:=q) (N:=N) φ A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,bound⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
  intro Ω G _ _ _ _ a₁ a₃ b₂ x y b J H d hj f a mark hc hl hL hv
  let z := fun j : ι × Fin 3 => jetLongNumerator a₁ a₃ b₂ (x j.1) (y j.1) (b j.1) j.2
  have val (v : PowerSeries R →+* K) :
      (fun j => v (z j)/12) = jetLongAt v a₁ a₃ b₂ x y b := by
    funext j
    exact congrFun (jetLong_specialize v a₁ a₃ b₂ (x j.1) (y j.1) (b j.1)) j.2
  have start : (fun j => i (PowerSeries.constantCoeff (z j))/12) =
      jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b := val (i.comp PowerSeries.constantCoeff)
  have c₀ : (fun j => PowerSeries.constantCoeff (a j).c.val) = (fun _ : ι => φ (A.eval 0)/2) :=
    funext fun j => (jetStandard_c_at (σ:=σ) φ A B h u (a j).c (hc j)).1
  have c₁ : (fun j => jetAt (φ u) (a j).c) = (fun _ : ι => φ (A.eval u)/2) :=
    funext fun j => (jetStandard_c_at (σ:=σ) φ A B h u (a j).c (hc j)).2
  have t := bound Ω G z J H d hj f a mark hc hl hL hv
  dsimp only at t
  rw [start,val e,c₀,c₁] at t
  exact t

end Q484.CrystalFull
