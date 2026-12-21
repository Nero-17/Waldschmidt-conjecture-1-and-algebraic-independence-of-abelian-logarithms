import Q484.HeightComplex.JetAtChart
import Q484.JointCrystal.CurveBoxOnHolomorphic
import Q484.MixedFull.ProductJet
namespace Q484.CrystalFull
open Q484.FourierCut Q484.Height Q484.HeightFull Q484.Mixed Q484.Arch Q484.Smooth
open MvPolynomial Filter Topology
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

theorem transport_box_chart {T P K F U X : Type} [Fintype T] [Fintype P]
    [Field K] [Field F] [Algebra K F] [DecidableEq X] {d : ℕ}
    (τ : F →+* ℂ) (denom : T → P)
    (W : Fin d → T × P → MvPolynomial (T × P) K)
    (q : U → MvPolynomial (T × P) K)
    (point : X → T → P → F) (b : (Fin d → ℂ) → T × P → ℂ)
    (v : Fin d → Fin d → ℂ) (p : X → Fin d → ℝ)
    (keep : X → Prop) (Ω : Set (Fin d → ℝ)) (η : ℝ)
    (hc : ∀ y, keep y → 3 * η ≤ Metric.infDist (p y) Ωᶜ →
      let x := fun j => (p y j : ℂ)
      (∀ t, point y t (denom t) ≠ 0) ∧
      (∀ j : T × P, τ (point y j.1 j.2 / point y j.1 (denom j.1)) = b x j) ∧
      (∀ j, AnalyticAt ℂ (fun z => b z j) x) ∧
      ∀ (z : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
        HasDerivAt (fun a : ℂ => b (x + ∑ i, (a • z) i • v i) j)
          (∑ i, z i * eval (b (x + ∑ l, (t • z) l • v l))
            (MvPolynomial.map (τ.comp (algebraMap K F)) (W i j))) t)
    (u : U) (J deg : ℕ) (B : ℝ) (hdeg : (q u).totalDegree ≤ deg)
    (hb : ∀ (ψ : K →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B) :
    ∃ (Q : MvPolynomial (T × P) F) (coeff : X → (Fin d → ℕ) → F),
      productJet J (fun y => jetAtPoint denom W q (point y) u) =
        shiftedJet (jetIndices d J) (globalJetOrder X d J) 1 coeff ∧
      Q.totalDegree ≤ deg ∧ (∀ (ψ : F →+* ℂ) j, ‖ψ (Q.coeff j)‖ ≤ B) ∧
      ∀ y, keep y → 3 * η ≤ Metric.infDist (p y) Ωᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
          τ (coeff y i) = holoMultiDeriv v i (conjugatePolynomial τ Q b)
            (fun j => (p y j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
  classical
  refine ⟨MvPolynomial.map (algebraMap K F) (q u),
    fun y => jetAtPoint denom W q (point y) u, rfl, ?_, ?_, ?_⟩
  · apply le_trans _ hdeg
    unfold MvPolynomial.totalDegree
    apply Finset.sup_mono
    intro j hj
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hj
    rw [MvPolynomial.mem_support_iff]
    exact fun he => hj (by rw [he,map_zero])
  · intro ψ j
    rw [MvPolynomial.coeff_map]
    exact hb (ψ.comp (algebraMap K F)) j
  intro y hy hd i _
  obtain ⟨hp,hx,ha,hder⟩ := hc y hy hd
  have he : conjugatePolynomial τ (MvPolynomial.map (algebraMap K F) (q u)) b =
      conjugatePolynomial (τ.comp (algebraMap K F)) (q u) b := by
    funext z
    unfold conjugatePolynomial
    rw [MvPolynomial.map_map]
  rw [he]
  exact jetAtChart τ denom W q (point y) hp b v _ hx ha hder u i
#print axioms transport_box_chart
end Q484.CrystalFull
