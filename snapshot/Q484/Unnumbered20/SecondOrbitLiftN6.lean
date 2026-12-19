import Q484.Unnumbered20.SecondOrbitResidualN6
import Q484.Local.PolynomialLift

namespace Q484.Unnumbered20
open scoped NumberField
open IsDedekindDomain MvPolynomial Q484.Smooth Q484.Local
set_option maxHeartbeats 1800000

theorem secondOrbitLiftN6 {K V I T Ξ : Type} [Field K] [NumberField K]
    [Fintype I] [DecidableEq I]
    (J : V → Type) [∀ v, Fintype (J v)] (F : V → Type)
    [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)] [∀ v, IsUltrametricDist (F v)]
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (F v)] (H P disc : ℝ)
    (w : V → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 →
      (prime v).valuation K x ≤ 1)
    (realLetters : Ξ → Matrix I I K) (q : Ξ)
    (original : ∀ v, Matrix I I (F v)) (correction : V → Matrix I I K)
    (shift : V → Matrix I I (MvPolynomial T K)) (x : ∀ v, T → F v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ size)
    (hl : ∀ v i j, ‖algebraMap K (F v) (realLetters q i j)‖ ≤ size)
    (ht : ∀ v i j, ‖(original v -
      ((shift v).map (MvPolynomial.map (algebraMap K (F v)))).map (eval (x v))) i j‖ ≤
      (2 : ℝ) ^ (-40 * P))
    (E : ∀ v, Matrix I I (F v))
    (he : ∀ v, E v = (realLetters q).map (algebraMap K (F v)) - original v +
      ((shift v).map (MvPolynomial.map (algebraMap K (F v)))).map (eval (x v)) *
      (1 - (correction v).map (algebraMap K (F v))))
    (A : ∀ v, Matrix I (J v) (F v)) (B : ∀ v, Matrix (J v) I (F v))
    (factor : ∀ v, E v = A v * B v) (dim : ∀ v, Fintype.card (J v) ≤ (E v).rank)
    (ha : ∀ v i k, ‖A v i k‖ ≤ (2 : ℝ) ^ H)
    (hb : ∀ v k j, ‖B v k j‖ ≤ (2 : ℝ) ^ H) :
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let u := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, (∀ l : HeightOneSpectrum (NumberField.RingOfIntegers K),
        l ≠ prime v → l.valuation K x ≤ 1) ∧
        ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R) →
    ∃ lift : V → Matrix I I K,
      ∃ D : Ideal (𝓞 K), D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)} ∧ D ≠ ⊥ ∧
      normalizedLogNorm D = (2 * (e : ℝ)) * Real.log p ∧
      (∀ v i j, IdealClears D (lift v i j)) ∧
      (∀ v i j (σ : K →+* ℂ), ‖σ (lift v i j)‖ ≤
        (Fintype.card (J v) : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        let letter := shift v * (correction v).map C + (lift v).map C
        (∀ i j, ‖algebraMap K (F v) (realLetters q i j)‖ ≤ size) ∧
        ∀ i j, ‖algebraMap K (F v) (realLetters q i j) -
          eval (x v) (MvPolynomial.map (algebraMap K (F v)) (letter i j))‖ ≤
          (2 : ℝ) ^ (-40 * P) := by
  intro L e u fw
  obtain ⟨lift, denom, arch, err⟩ := normalized_joint_lift J F
    (fun v a b => IsUltrametricDist.norm_add_le_max a b)
    p H P disc w hw prime compatible E A B factor dim ha hb fw
  refine ⟨lift, Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)},
    rfl, natCast_span_ne_bot (pow_pos hp.out.pos _), ?_, ?_, arch, ?_⟩
  · rw [normalizedLogNorm_natCast, Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  · intro v i j
    apply idealClears_natCast
    rw [Nat.cast_pow]
    exact denom v i j
  · intro v
    refine ⟨(err v).1, ?_⟩
    intro letter
    refine secondOrbitResidualN6 (x v) realLetters (fun _ => letter) q (original v)
      ((correction v).map (algebraMap K (F v)))
      ((shift v).map (MvPolynomial.map (algebraMap K (F v)))) (lift v)
      P size hs (hl v) ?_ ?_ ?_
    · ext i j : 2
      simp only [letter, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
        map_add, map_sum, map_mul, MvPolynomial.map_C]
    · exact ht v
    · rw [← he v]
      exact (err v).2

#print axioms secondOrbitLiftN6
end Q484.Unnumbered20
