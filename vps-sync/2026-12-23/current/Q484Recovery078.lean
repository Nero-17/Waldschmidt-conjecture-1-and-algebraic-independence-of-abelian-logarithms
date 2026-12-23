import Q484.Spectral.WeightedChain
import Q484.Spectral.LaurentNodes
namespace Q484.Spectral
open Polynomial
open scoped Classical

theorem recovery078_center (N : ℕ) (p : GaussianInt[X]) :
    gaussianPlus (p.coeff N) + gaussianMinus (p.coeff N) =
      2 * (gaussianRealCoeff N p 0 : ℂ) ∧
    (p.coeff N = 0 → gaussianPlus (p.coeff N) = 0 ∧ gaussianMinus (p.coeff N) = 0) := by
  refine ⟨by simpa [gaussianRealCoeff] using gaussianPair (p.coeff N), ?_⟩
  intro h
  simp [h]

theorem recovery078_eval {s d t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix (EndIndex s d) ι GaussianInt[X]) (R : Matrix ι (EndIndex s d) GaussianInt[X])
    (l m r : ℕ) (j : Fin (2 * (t*(l+s*m+r)) + 1)) (b : Bool) :
    let N := t*(l+s*m+r)
    let z := laurentNodes N j
    let f := if b then gaussianPlus else gaussianMinus
    signedEvaluation (t := t) (weightedChain 1 M L R) N z b =
      (fun y => ∏ k : Fin t,
          (L.map (gaussianEval f l z) *
            gaugeProduct (fun i => (M (fun j => y (.inr j) k) i).map (gaussianEval f m z)) s *
            R.map (gaussianEval f r z)) (y (.inl 1) k) (y (.inl 0) k) : SiteTensor s d t) := by
  intro N z f
  have hz : z ≠ 0 := laurentNodes_ne_zero N j
  have hc : gaussianEval f N z 1 * z ^ N = 1 := by
    simp only [gaussianEval,map_one,mul_one,zpow_neg,zpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero N hz)
  have he := weightedChain_eval (t := t) 1 M L R N l m r z hz b
  dsimp only at he
  change gaussianEval (if b then gaussianPlus else gaussianMinus) N z 1 * z ^ (t*(l+s*m+r)) = 1 at hc
  rw [hc,one_smul] at he
  exact he
end Q484.Spectral
