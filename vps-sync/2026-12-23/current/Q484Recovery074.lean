import JActualAppChainLegs
import Q484.Spectral.PolynomialStep
namespace Q484.Spectral
open Polynomial
open scoped Classical
set_option maxHeartbeats 3000000

theorem recovery074_nodes {s d r : ℕ} (hs : 0 < s)
    {C H : Type} [Fintype C] [Fintype H]
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (V : Fin s → Bool → Matrix H H GaussianInt[X])
    (P : Fin s → Bool → Matrix (C × H) (Fin r) GaussianInt[X])
    (D : Fin s → Bool → Matrix (Fin r) (C × H) GaussianInt[X])
    (model : ∀ j : Fin s, ∀ w, M w j.rev.val =
      polynomialStep (V j (decide (w j.rev = 1))) (P j (decide (w j.rev = 1)))
        (D j (decide (w j.rev = 1))))
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    ∃ A : Fin s → Bool → Matrix (C × H) (C × H) ℂ, (∀ j b, (A j b).rank ≤ r) ∧
    ∀ j, ∃ X : ∀ i, Matrix (transferInput s d C H i) (chainLegDim29 hs d C H j i) ℂ,
      chainFactor (fun w i => (M w i).map (gaussianEval f (l+m) z)) R L j =
        contractSites X (chainLegTensor29 hs
          (fun k b => (V k b).map (gaussianEval f (l+m) z))
          (fun k => A k true) (fun k => A k false) L j) := by
  choose A rank form using fun j b =>
    polynomialStep_eval (V j b) (P j b) (D j b) f l m z hz
  refine ⟨A,rank,actualChainLegs29 hs _ R L _ _ _ ?_⟩
  intro j w u v
  rw [model j w]
  simpa only [show (if decide (w j.rev = 1) then A j true else A j false) =
      A j (decide (w j.rev = 1)) by cases decide (w j.rev = 1) <;> rfl] using
    form j (decide (w j.rev = 1)) u v
end Q484.Spectral
