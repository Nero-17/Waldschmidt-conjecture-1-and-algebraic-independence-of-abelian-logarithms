import Q484.HeightComplex.TaylorGenerators
import Q484.FourierCut.PolyBall

open Filter Topology
namespace Q484.Height
open Q484.FourierCut Q484.Mixed MvPolynomial
noncomputable section
set_option maxHeartbeats 1800000

theorem taylorEmbeddedJet {K ρ U : Type} [Field K] [Fintype ρ] {n : ℕ}
    (τ : K →+* ℂ) (W : Fin n → ρ → MvPolynomial ρ K)
    (q : U → MvPolynomial ρ K) (b : (Fin n → ℂ) → ρ → ℂ)
    (v : Fin n → Fin n → ℂ) (p : Fin n → ℂ)
    (ha : ∀ j, AnalyticAt ℂ (fun z => b z j) p)
    (hd : ∀ (z : Fin n → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • z) i • v i) j)
        (∑ i, z i * eval (b (p + ∑ l, (t • z) l • v l)) (MvPolynomial.map τ (W i j))) t)
    (u : U) (k : Fin n → ℕ) :
    holoMultiDeriv v k (fun z => eval (b z) (MvPolynomial.map τ (q u))) p /
      (∏ j, ((k j).factorial : ℂ)) =
      eval (b p) (MvPolynomial.map τ (mixedJetPoly W q u k)) := by
  letI := τ.toAlgebra
  let L : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).smulRight (v i)
  have hL (z : Fin n → ℂ) : L z = ∑ i, z i • v i := by simp [L]
  let φ := fun z : Fin n → ℂ => p + ∑ i, z i • v i
  have hc : AnalyticAt ℂ φ 0 := by
    unfold φ
    simp_rw [← hL]
    exact analyticAt_const.add (L.analyticAt _)
  let g := fun z : Fin n → ℂ => b (p + ∑ i, z i • v i)
  have hg (j : ρ) : AnalyticAt ℂ (fun z => g z j) 0 := by
    have h : AnalyticAt ℂ (fun z => b z j) (φ 0) := by
      simpa [φ] using ha j
    exact h.comp hc
  have hf (s : MvPolynomial ρ ℂ) : AnalyticAt ℂ (fun z => eval (b z) s) p := by
    induction s using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact analyticAt_const
    | add a c ia ic => simp only [map_add]; exact ia.add ic
    | mul_X a j ia => simp only [map_mul, eval_X]; exact ia.mul (ha j)
  have hmap (y : ρ → ℂ) (s : MvPolynomial ρ K) :
      eval y (MvPolynomial.map τ s) = aeval y s := by
    rw [← eval₂_eq_eval_map, aeval_def] <;> rfl
  rw [hmap (b p), show b p = g 0 by simp [g]]
  refine taylorGeneratorJet W q g hg ?_ u v p _ (hf _) ?_ k
  · intro z j
    simpa only [g,hmap] using hd z j
  · exact Eventually.of_forall fun z => hmap _ _

end
end Q484.Height
