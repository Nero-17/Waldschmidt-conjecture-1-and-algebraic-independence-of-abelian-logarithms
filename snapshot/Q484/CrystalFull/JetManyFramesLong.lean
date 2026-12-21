import Q484.CrystalFull.JetManyFrames
import Q484.CrystalFull.JetManyLong
namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι τ F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]


set_option maxHeartbeats 2600000 in
theorem jetManyFrames_long (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) 
    (M : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K)
    (frames : ∀ s, JetManyFrames (σ:=σ) φ (A s) (B s) (h s) i ρ N (M s)) :
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (ξ : ι → σ → Fin 2 → K)
    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β))

    (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => M (c j) u e *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r

  unfold JetManyFrames at frames
  dsimp only at frames
  choose Q D frame using frames
  obtain ⟨q,hq⟩ := (Set.finite_range Q).bddAbove
  obtain ⟨n,hn⟩ := (Set.finite_range D).bddAbove
  obtain ⟨E,hE⟩ := jetManyLong (σ:=σ) (ι:=ι) (q:=q) (N:=n) φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,bound⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
  intro Ω G _ _ _ _ a₁ a₃ b₂ x y b J H d hj f ξ mark hξ
  choose a h₁ h₂ h₃ hl hL hv using fun j => frame (c j) u hu e es (ξ j) (hξ j)
  have est := bound Ω G a₁ a₃ b₂ x y b J H d hj f a mark h₃ hl
    (fun j k l m hm => (hL j k l m hm).trans
      (mul_le_mul_of_nonneg_right (hq (Set.mem_range_self (c j))) (Nat.cast_nonneg m)))
    (fun j t k => (hv j t k).trans (hn (Set.mem_range_self (c j))))
  simpa only [h₁,h₂] using est
end Q484.CrystalFull
