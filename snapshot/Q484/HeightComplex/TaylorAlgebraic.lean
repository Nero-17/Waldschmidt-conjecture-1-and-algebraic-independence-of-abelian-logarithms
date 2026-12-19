import Q484.HeightComplex.TaylorEmbedded

namespace Q484.Height
open MvPolynomial Q484.Mixed Q484.FourierCut Filter Topology
set_option maxHeartbeats 1600000

theorem taylorAlgebraicJet {K F ρ U : Type} [Field K] [Field F] [Algebra K F]
    [Fintype ρ] {n : ℕ}
    (τ : F →+* ℂ) (W : Fin n → ρ → MvPolynomial ρ K)
    (q : U → MvPolynomial ρ K) (b : (Fin n → ℂ) → ρ → ℂ)
    (v : Fin n → Fin n → ℂ) (p : Fin n → ℂ)
    (x : ρ → F) (hx : ∀ j, τ (x j) = b p j)
    (ha : ∀ j, AnalyticAt ℂ (fun z => b z j) p)
    (hd : ∀ (z : Fin n → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • z) i • v i) j)
        (∑ i, z i * eval (b (p + ∑ l, (t • z) l • v l))
          (MvPolynomial.map (τ.comp (algebraMap K F)) (W i j))) t)
    (u : U) (k : Fin n → ℕ) :
    τ (aeval x (mixedJetPoly W q u k)) =
      holoMultiDeriv v k (fun z => eval (b z)
        (MvPolynomial.map (τ.comp (algebraMap K F)) (q u))) p /
      (∏ j, ((k j).factorial : ℂ)) := by
  rw [taylorEmbeddedJet _ W q b v p ha hd u k]
  suffices ∀ s : MvPolynomial ρ K, τ (aeval x s) =
      eval (b p) (MvPolynomial.map (τ.comp (algebraMap K F)) s) from this _
  intro s
  induction s using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, map_C, eval_C, RingHom.comp_apply]
  | add a c ia ic => simp only [map_add, ia, ic]
  | mul_X a j ia => simp only [map_mul, map_X, aeval_X, eval_X, hx, ia]

#print axioms taylorAlgebraicJet
end Q484.Height
