import Q484.CrystalFull.JetManyAtPoint
import Q484.CrystalFull.JetTransportLong

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι τ F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]

noncomputable def jetManyLongAt (c : ι → τ) (e : PowerSeries R →+* K)
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y d : ι → PowerSeries R) (j : ι × Fin 3) : K :=
  jetLongAt e (a₁ (c j.1)) (a₃ (c j.1)) (b₂ (c j.1)) x y d j

set_option maxHeartbeats 2600000 in
theorem jetManyLong (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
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
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (a : ι → JetFrameData σ K (φ u))
    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β))
    (hc : ∀ j, (a j).c.val = (r (c j)).c)
    (hl : ∀ j, (a j).L.map PowerSeries.derivative = !![(r (c j)).α,(r (c j)).β;-(r (c j)).k,-(r (c j)).α] * (a j).L)
    (hL : ∀ j b k (n : ℕ), 0 < n → ‖PowerSeries.coeff n ((a j).L b k)‖ ≤ q*n)
    (hv : ∀ j t b, ‖((a j).B *ᵥ (a j).ξ t) b‖ ≤ N),
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => (a j).B *ᵥ (a j).ξ k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) (fun j => (a j).ξ)
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r
  obtain ⟨E,hE⟩ := jetManyAtPoint (σ:=σ) (ι:=ι) (q:=q) (N:=N) φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,bound⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
  intro Ω G _ _ _ _ a₁ a₃ b₂ x y b J H d hj f a mark hc hl hL hv
  let z := fun j : ι × Fin 3 => jetLongNumerator (a₁ (c j.1)) (a₃ (c j.1)) (b₂ (c j.1)) (x j.1) (y j.1) (b j.1) j.2
  have val (v : PowerSeries R →+* K) :
      (fun j => v (z j)/12) = jetManyLongAt c v a₁ a₃ b₂ x y b := by
    funext j
    exact congrFun (jetLong_specialize v (a₁ (c j.1)) (a₃ (c j.1)) (b₂ (c j.1)) (x j.1) (y j.1) (b j.1)) j.2
  have start : (fun j => i (PowerSeries.constantCoeff (z j))/12) =
      jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b := val (i.comp PowerSeries.constantCoeff)
  have c₀ : (fun j => PowerSeries.constantCoeff (a j).c.val) = (fun j : ι => φ ((A (c j)).eval 0)/2) :=
    funext fun j => (jetStandard_c_at (σ:=σ) φ (A (c j)) (B (c j)) (h (c j)) u (a j).c (hc j)).1
  have c₁ : (fun j => jetAt (φ u) (a j).c) = (fun j : ι => φ ((A (c j)).eval u)/2) :=
    funext fun j => (jetStandard_c_at (σ:=σ) φ (A (c j)) (B (c j)) (h (c j)) u (a j).c (hc j)).2
  have t := bound Ω G z J H d hj f a mark hc hl hL hv
  dsimp only at t
  rw [start,val e,c₀,c₁] at t
  exact t

end Q484.CrystalFull

