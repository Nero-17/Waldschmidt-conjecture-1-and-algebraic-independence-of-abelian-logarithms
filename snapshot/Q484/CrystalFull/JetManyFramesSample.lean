import Q484.CrystalFull.JetManyFramesLong
import Q484.CrystalFull.JetManyReceive
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Smooth
variable {σ ι τ F K R : Type*} [CommRing R] [Field F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι] [Fintype τ] [Nonempty τ]
private theorem jetManyFrames_int (m : ℤ) : ‖(m:K)‖ ≤ 1 := by
  have aux (n : ℕ) : ‖(n:K)‖ ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih norm_one.le)
  cases m with
  | ofNat n => simpa using aux n
  | negSucc n =>
    have e : (↑(Int.negSucc n) : K) = -((↑(n+1 : ℕ)) : K) := by push_cast; ring
    rw [e,norm_neg]
    exact aux (n+1)

noncomputable def jetManySample (ξ ξ₀ ξstar : ι → σ → Fin 2 → K)
    (marked : ι → Bool) (n₀ : ℕ) (l : ι → ℤ) (j : ι) (t : σ) : Fin 2 → K :=
  if marked j then ξ j t - ((↑((n₀ : ℤ)*l j) : K)) • ξ₀ j t else ξstar j t

theorem jetManySample_bound (ξ ξ₀ ξstar : ι → σ → Fin 2 → K)
    (marked : ι → Bool) (n₀ : ℕ) (l : ι → ℤ) (j : ι) (t : σ) (k : Fin 2) :
    ‖jetManySample ξ ξ₀ ξstar marked n₀ l j t k‖ ≤ max (max ‖ξ‖ ‖ξ₀‖) ‖ξstar‖ := by
  have coord (v : ι → σ → Fin 2 → K) : ‖v j t k‖ ≤ ‖v‖ :=
    (norm_le_pi_norm (v j t) k).trans ((norm_le_pi_norm (v j) t).trans (norm_le_pi_norm v j))
  unfold jetManySample
  split
  · apply le_max_of_le_left
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg,norm_mul]
    exact max_le_max (coord ξ) ((mul_le_of_le_one_left (norm_nonneg _) (jetManyFrames_int _)).trans (coord ξ₀))
  · exact le_max_of_le_right (coord ξstar)

set_option maxHeartbeats 2600000 in
theorem jetManyFrames_sample [NumberField F] (φ : F →+* K) (c : ι → τ) (A B : τ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : τ → Polynomial R) (hΔ : ∀ s, IsUnit ((Δ s).eval 0)) (he : ∀ s, (A s^3-27*B s^2).map φ = (Δ s).map i)
    (hc₄ : ∀ s, Polynomial.C (12:K) * (A s).map φ = (c₄ s).map i) 
    (ξi ξ₀ ξstar : ι → σ → Fin 2 → K)
    (U : τ → F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K)
    (frames : ∀ s, JetManyFrames (σ:=σ) φ (A s) (B s) (h s) i ρ (max (max ‖ξi‖ ‖ξ₀‖) ‖ξstar‖) (U s)) :
    let r := fun s => jetStandardBase (σ := σ) φ (A s) (B s) (h s)
    ∃ E : ℕ, ∀ (u : F), ‖φ u‖ < ρ →
    ∃ d₀ r₀ k : ℕ, ∃ C₀ : ℝ, 0 < d₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (marked : ι → Bool) (n₀ : ℕ) (l : ι → ℤ) (Ω G : ι → Type*) [∀ j, Field (Ω j)] [∀ j, CharZero (Ω j)] [∀ j, Algebra K (Ω j)] [∀ j, AddCommGroup (G j)]
    (a₁ a₃ b₂ : τ → PowerSeries R) (x y b : ι → PowerSeries R) (J : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (mark : ∀ j, let z := jetLongNumerator (a₁ (c j)) (a₃ (c j)) (b₂ (c j)) (x j) (y j) (b j); Nonempty (JetMarkedSection K (Ω j) (G j) (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) (r (c j)).c (r (c j)).B (r (c j)).α (r (c j)).β)),
    let ξ := jetManySample ξi ξ₀ ξstar marked n₀ l
    let T := jetPointFamily (jetManyLongAt c (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval 0)/2) (fun j k => U (c j) u e *ᵥ ξ j k)
    let S := jetPointFamily (jetManyLongAt c e a₁ a₃ b₂ x y b)
      (fun j => φ ((A (c j)).eval u)/2) ξ
    ∀ D b₀ : ℕ, f.totalDegree ≤ D → 0 < b₀ →
    MvPolynomial.C (b₀ : F) * f ∈ jetIntegral _ (integralClosure ℤ F).toSubring →
    ∀ W L P M : ℝ, 0 ≤ W → p ≤ (2:ℝ)^W → 0 < L → ‖φ u‖ / ρ ≤ (2:ℝ)^(-L) →
    0 ≤ M → jetGaussNorm φ f ≤ M →
    let H := ⌈(W*(E*(D+J+1) : ℕ) + 30*P)/L⌉₊
    let Q := jetManyTransport c A B f u H
    let den := r₀^(D+H*k)*(H.factorial*d₀^H*b₀)
    let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+C₀*((D:ℝ)+H)
    0 < den ∧ Real.log den ≤ Real.log b₀ + cost ∧
    Q.totalDegree ≤ D+H*k ∧
    MvPolynomial.C (den : F) * Q ∈ jetIntegral _ (integralClosure ℤ F).toSubring ∧
    (∀ ψ : F →+* ℂ, Real.log (max 1 (simplexMass (MvPolynomial.map ψ (MvPolynomial.C (den : F) * Q)))) ≤
      Real.log b₀ + Real.log (max 1 (simplexMass (MvPolynomial.map ψ f))) + 2*cost) ∧
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H)))‖ ≤
      (2:ℝ)^(-30*P)*M := by
  intro r

  unfold JetManyFrames at frames
  dsimp only at frames
  choose Q D frame using frames
  obtain ⟨q,hq⟩ := (Set.finite_range Q).bddAbove
  obtain ⟨n,hn⟩ := (Set.finite_range D).bddAbove
  obtain ⟨E,hE⟩ := jetManyReceive (σ:=σ) (q:=q) (N:=n) φ c A B h i hi hr hr' hp Δ c₄ hΔ he hc₄
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,bound⟩ := hE u hu
  refine ⟨d₀,r₀,k,C₀,hd,hr₀,hC,e,ex,es,?_⟩
  intro marked n₀ l Ω G _ _ _ _ a₁ a₃ b₂ x y b J d hj f mark
  let ξ := jetManySample ξi ξ₀ ξstar marked n₀ l
  have hξ := jetManySample_bound ξi ξ₀ ξstar marked n₀ l
  choose a h₁ h₂ h₃ hl hL hv using fun j => frame (c j) u hu e es (ξ j) (hξ j)
  have est := bound Ω G a₁ a₃ b₂ x y b J d hj f a mark h₃ hl
    (fun j k l m hm => (hL j k l m hm).trans
      (mul_le_mul_of_nonneg_right (hq (Set.mem_range_self (c j))) (Nat.cast_nonneg m)))
    (fun j t k => (hv j t k).trans (hn (Set.mem_range_self (c j))))
  simpa only [h₁,h₂] using est

#print axioms jetManyFrames_sample
end Q484.CrystalFull
