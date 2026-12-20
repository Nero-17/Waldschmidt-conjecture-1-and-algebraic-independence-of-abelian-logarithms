import Q484.MixedFull.CorrectedTorusClose
import Q484.MixedFull.TorusJetPolynomial

namespace Q484.QuantTheta
open Q484.Mixed MvPolynomial
open scoped Classical
set_option maxHeartbeats 3000000

theorem correctedSamples {F G U T Ω S : Type} [Fintype U] [Fintype T] [Field F]
    {d J : ℕ} (places : Finset S) (K : ↥places → Type)
    [∀ v, NontriviallyNormedField (K v)] [∀ v, CompleteSpace (K v)] [∀ v, CharZero (K v)]
    [∀ v, IsUltrametricDist (K v)]
    (embed : ∀ v, F →+* K v) (point : ∀ v, U ⊕ T → K v) (shift : S → Equiv.Perm G)
    (p N cut : ℕ) (prime : p.Prime) (hN : ¬p ∣ N)
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1)
    (hsmall : ∀ v, ‖(p : K v)‖ < 1) (hrp : ∀ v, r^(p-1) ≤ ‖(p : K v)‖)
    (hu : ∀ v i, ‖point v (.inr i)‖ ≤ r/2) (row : G → ℕ)
    (ζ y₀ : G → T → Fˣ) (hζ : ∀ y i, (ζ y i : F)^N = 1)
    (hy : ∀ v y i, embed v (y₀ y i : F) =
      NormedSpace.exp (((row (shift v.val y) : K v) / N) * point v (.inr i)) *
        embed v (ζ (shift v.val y) i : F))
    (χ : Ω → T → ℤ) (t : Fin d) (w : Ω → G → Fin d → F)
    (W : Ω → G → Fin d → MvPolynomial (U ⊕ T) F)
    (hc : J ≤ cut) {B : ℝ} (hB : 1 ≤ B) :
    let φ := fun v => (eval (point v)).comp (MvPolynomial.map (embed v))
    let b := fun u y => torusJet (y₀ y) (χ u) (w u y)
    let Q := fun u y => correctedTorusJet U (row y) N (ζ y) (χ u) t (W u y) cut
    (∀ v u y i, φ v (W u (shift v.val y) i) = embed v (w u y i) -
      (if i = t then ∑ a, (χ u a : K v) * point v (.inr a) else 0)) →
    (∀ v u y i, ‖φ v (W u (shift v.val y) i)‖ ≤ B*r) →
    ∀ v u y j, (∑ i, j i) ≤ J →
      ‖embed v (b u y j) - φ v (Q u (shift v.val y) j)‖ ≤ (1/2:ℝ)^(cut+1)*B^J ∧
      ‖embed v (b u y j)‖ ≤ B^J := by
  intro φ b Q hW hw v u y j hj
  let vec := fun a : U => point v (.inl a)
  let logT := fun a : T => point v (.inr a)
  have he : Sum.elim vec logT = point v := by funext a; cases a <;> rfl
  constructor
  · have h := correctedTorusClose (embed v) prime (hsmall v) hr hr1 (hrp v) vec logT
      (hu v) (χ u) hN (row (shift v.val y)) (ζ (shift v.val y)) (hζ _) (y₀ y) (hy v y)
      t (w u y) (W u (shift v.val y)) j hj hc hB
    rw [he] at h
    exact h (hW v u y) (hw v u y)
  · have hl : ‖∑ a, (χ u a : K v) * logT a‖ ≤ r/2 := by
      simpa using (exp_monomial prime (hsmall v) hr hr1 (hrp v) logT (hu v) (χ u)
        (show ¬p ∣ 1 from prime.not_dvd_one) 1).1
    have hb (i : Fin d) : ‖embed v (w u y i)‖ ≤ B*r := by
      have hi := hw v u y i
      rw [hW] at hi
      by_cases h : i = t
      · rw [if_pos h] at hi
        have hsum := IsUltrametricDist.norm_add_le_max
          (embed v (w u y i) - ∑ a, (χ u a : K v) * logT a) (∑ a, (χ u a : K v) * logT a)
        rw [sub_add_cancel] at hsum
        exact hsum.trans (max_le hi (hl.trans (by nlinarith)))
      · simpa only [if_neg h,sub_zero] using hi
    have weight := torusJetWeight_bound prime (hsmall v) hr hr1 (hrp v) hB
      (fun i => embed v (w u y i)) hb j hj
    exact (torusJetPolynomial_close (embed v) prime (hsmall v) hr hr1 (hrp v) vec logT
      (hu v) (χ u) hN (row (shift v.val y)) (ζ (shift v.val y)) (hζ _) (y₀ y) (hy v y)
      (w u y) (fun i => C (w u y i)) j cut weight (fun i => by simp)).2

#print axioms correctedSamples
end Q484.QuantTheta
