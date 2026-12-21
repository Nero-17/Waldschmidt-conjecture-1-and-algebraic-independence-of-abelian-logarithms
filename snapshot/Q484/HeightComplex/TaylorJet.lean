import Q484.FourierCut.JetValue
import Q484.MixedFull.JetPolynomialCost

open Filter Topology
namespace Q484.Height
open Q484.Readout Q484.FourierCut Q484.Mixed MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000

variable {K R ρ U : Type} [Field K] [CommRing R] [Algebra K R] [Algebra K ℂ]
    [Fintype ρ] {n : ℕ}

/-- Invariant derivations on an arbitrary chart algebra, with a complex realization
along the chosen directions. No vector-extension hypothesis is required. -/
theorem taylorMixedJet (W : Fin n → ρ → MvPolynomial ρ K)
    (q : U → MvPolynomial ρ K) (x : ρ → R)
    (D : Fin n → Derivation K R R) (hW : ∀ i j, aeval x (W i j) = D i (x j))
    (ev : R →ₐ[K] ℂ) (g : R → (Fin n → ℂ) → ℂ)
    (h0 : ∀ s, g s 0 = ev s)
    (hD : ∀ (z : Fin n → ℂ) s, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => g s (a • z)) (∑ i, z i * g (D i s) (t • z)) t)
    (u : U) (v : Fin n → Fin n → ℂ) (p : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f p) (hg : AnalyticAt ℂ (g (aeval x (q u))) 0)
    (he : ∀ᶠ z in 𝓝 (0 : Fin n → ℂ), f (p + ∑ j, z j • v j) = g (aeval x (q u)) z)
    (k : Fin n → ℕ) :
    holoMultiDeriv v k f p / (∏ j, ((k j).factorial : ℂ)) =
      aeval (fun i => ev (x i)) (mixedJetPoly W q u k) := by
  obtain ⟨r,hr,hs⟩ := algebraicJet_series (RingHom.id ℂ) (fun i => D i)
    ev g h0 hD (aeval x (q u)) hg
  have eq : algebraicJet (fun i => D i) ev (aeval x (q u)) k =
      aeval (fun i => ev (x i)) (mixedJetPoly W q u k) :=
    mixedJetPoly_eval W q x D hW ev (AlgHom.id K ℂ) u k
  rw [← eq]
  refine (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun j _ => ?_))).mpr ?_
  · exact_mod_cast (Nat.factorial_pos (k j)).ne'
  apply holoMultiDeriv_eq_coeff (algebraicJet (fun i => D i) ev (aeval x (q u))) v p hf
  filter_upwards [he, Metric.ball_mem_nhds (0 : Fin n → ℂ) hr] with z hz hz'
  rw [hz]
  exact hs z (by simpa using hz')

end
end Q484.Height
