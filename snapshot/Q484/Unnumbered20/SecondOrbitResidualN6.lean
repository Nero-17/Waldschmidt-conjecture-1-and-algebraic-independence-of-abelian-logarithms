import Q484.ExtensionsFull.WaveReceive
import Q484.Local.LocalResidual
import Q484.Local.JetTailBridge

namespace Q484.Unnumbered20
open Q484.Local MvPolynomial

theorem secondOrbitResidualN6 {F K V J Ξ : Type} [Field F] [NormedField K]
    [Algebra F K] [IsUltrametricDist K] [Fintype J] [DecidableEq J]
    (x : V → K) (realLetters : Ξ → Matrix J J F)
    (letters : Ξ → Matrix J J (MvPolynomial V F)) (q : Ξ)
    (original correction : Matrix J J K) (sample : Matrix J J (MvPolynomial V K))
    (lift : Matrix J J F) (P B : ℝ) (hB : (2 : ℝ) ^ (-40 * P) ≤ B)
    (hL : ∀ i j, ‖algebraMap F K (realLetters q i j)‖ ≤ B)
    (hpoly : (letters q).map (MvPolynomial.map (algebraMap F K)) =
      sample * correction.map C + (lift.map (algebraMap F K)).map C)
    (ht : ∀ i j, ‖(original - sample.map (eval x)) i j‖ ≤ (2 : ℝ) ^ (-40 * P))
    (hl : ∀ i j, ‖((realLetters q).map (algebraMap F K) - original +
      sample.map (eval x) * (1 - correction) - lift.map (algebraMap F K)) i j‖ ≤
      (2 : ℝ) ^ (-40 * P)) :
    (∀ i j, ‖algebraMap F K (realLetters q i j)‖ ≤ B) ∧
    (∀ i j, ‖algebraMap F K (realLetters q i j) -
      eval x (MvPolynomial.map (algebraMap F K) (letters q i j))‖ ≤ (2 : ℝ) ^ (-40 * P)) := by
  have h := local_shift_residual (fun a b : K => IsUltrametricDist.norm_add_le_max a b)
    ((realLetters q).map (algebraMap F K)) original correction sample x lift P B hB hL ht hl
  refine ⟨hL, fun i j => ?_⟩
  change ‖algebraMap F K (realLetters q i j) -
    eval x (((letters q).map (MvPolynomial.map (algebraMap F K))) i j)‖ ≤ _
  rw [hpoly]
  exact h.1 i j

#print axioms secondOrbitResidualN6

theorem secondOrbitJetResidualN6 {F K V J Ξ : Type} [Field F] [NormedField K]
    [Algebra F K] [IsUltrametricDist K] [Fintype J] [DecidableEq J]
    (x : V → K) (realLetters : Ξ → Matrix J J F)
    (letters : Ξ → Matrix J J (MvPolynomial V F)) (q : Ξ)
    (original correction : Matrix J J K) (shift : Matrix J J (MvPolynomial V F))
    (lift : Matrix J J F) (P B : ℝ) (hB : (2 : ℝ) ^ (-40 * P) ≤ B)
    (hL : ∀ i j, ‖algebraMap F K (realLetters q i j)‖ ≤ B)
    (jet : J → J → (V →₀ ℕ) → MvPolynomial V F)
    {r δ H c cost : ℝ} (hr : 0 ≤ r) (hx : ∀ i, ‖x i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-c)) (hp : 0 ≤ P) (hc : 0 < c)
    (small : H ≤ P) (scale : 41 ≤ c * cost)
    (keep : Finset (V →₀ ℕ))
    (trunc : ∀ a : V →₀ ℕ, (∑ k ∈ a.support, a k) ≤ ⌈cost * P⌉₊ → a ∈ keep)
    (hshift : shift = jetPolynomial keep jet)
    (gauss : ∀ i j a, ‖eval x (MvPolynomial.map (algebraMap F K) (jet i j a))‖ *
      δ ^ (∑ k ∈ a.support, a k) ≤ (2 : ℝ) ^ H)
    (series : ∀ i j, HasSum (fun a => eval x (MvPolynomial.map (algebraMap F K) (jet i j a)) *
      ∏ k ∈ a.support, x k ^ a k) (original i j))
    (hpoly : (letters q).map (MvPolynomial.map (algebraMap F K)) =
      shift.map (MvPolynomial.map (algebraMap F K)) * correction.map C +
        (lift.map (algebraMap F K)).map C)
    (hl : ∀ i j, ‖((realLetters q).map (algebraMap F K) - original +
      (shift.map (MvPolynomial.map (algebraMap F K))).map (eval x) * (1 - correction) -
      lift.map (algebraMap F K)) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) :
    (∀ i j, ‖algebraMap F K (realLetters q i j)‖ ≤ B) ∧
    (∀ i j, ‖algebraMap F K (realLetters q i j) -
      eval x (MvPolynomial.map (algebraMap F K) (letters q i j))‖ ≤ (2 : ℝ) ^ (-40 * P)) := by
  have ht := jetTailBridge (algebraMap F K) (fun a b : K => IsUltrametricDist.norm_add_le_max a b)
    original shift jet x hr hx margin ratio hp hc small scale keep trunc hshift gauss series
  exact secondOrbitResidualN6 x realLetters letters q original correction
    (shift.map (MvPolynomial.map (algebraMap F K))) lift P B hB hL hpoly ht hl

#print axioms secondOrbitJetResidualN6
end Q484.Unnumbered20
