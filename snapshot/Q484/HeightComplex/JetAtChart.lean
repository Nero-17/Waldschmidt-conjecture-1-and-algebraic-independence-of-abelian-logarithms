import Q484.HeightComplex.TaylorAlgebraic
import Q484.HeightFull.JetAtPoint
import Q484.FourierCut.Polynomial

namespace Q484.Height
open Q484.FourierCut Q484.Mixed Q484.HeightFull MvPolynomial Filter Topology
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {T P K F U : Type} [Fintype T] [Fintype P] [Field K] [Field F] [Algebra K F]
    {n : ℕ}

/-- Equality of the physical jet on the affine chart and the divided
derivative of the same polynomial used for Fourier truncation. -/
theorem jetAtChart (τ : F →+* ℂ) (denom : T → P)
    (W : Fin n → T × P → MvPolynomial (T × P) K)
    (q : U → MvPolynomial (T × P) K)
    (point : T → P → F) (hp : ∀ t, point t (denom t) ≠ 0)
    (b : (Fin n → ℂ) → T × P → ℂ)
    (v : Fin n → Fin n → ℂ) (p : Fin n → ℂ)
    (hx : ∀ j : T × P, τ (point j.1 j.2 / point j.1 (denom j.1)) = b p j)
    (ha : ∀ j, AnalyticAt ℂ (fun z => b z j) p)
    (hd : ∀ (z : Fin n → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • z) i • v i) j)
        (∑ i, z i * eval (b (p + ∑ l, (t • z) l • v l))
          (MvPolynomial.map (τ.comp (algebraMap K F)) (W i j))) t)
    (u : U) (k : Fin n → ℕ) :
    τ (jetAtPoint denom W q point u k) =
      holoMultiDeriv v k (conjugatePolynomial (τ.comp (algebraMap K F)) (q u) b) p /
      (∏ j, ((k j).factorial : ℂ)) := by
  rw [jetAtPoint_on denom W q point hp]
  exact taylorAlgebraicJet τ W q b v p
    (fun j : T × P => point j.1 j.2 / point j.1 (denom j.1)) hx ha hd u k

#print axioms jetAtChart
end Q484.Height
