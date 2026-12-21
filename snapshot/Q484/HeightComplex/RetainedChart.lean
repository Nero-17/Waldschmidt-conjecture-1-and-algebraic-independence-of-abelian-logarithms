import Q484.HeightComplex.JetAtChart
import Q484.HeightComplex.ModeMatrix
import Q484.Quant.Support

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {T P K F U : Type} [Fintype T] [Fintype P] [Field K] [Field F] [Algebra K F]
    {d N J ℓ H bits D : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem hpRetainedChart (τ : F →+* ℂ) (denom : T → P)
    (W : Fin d → T × P → MvPolynomial (T × P) K)
    (q : U → MvPolynomial (T × P) K) (u : U) (point : G → T → P → F)
    (b : (Fin d → ℂ) → T × P → ℂ) (v : Fin d → Fin d → ℂ)
    {Ω : Set (Fin d → ℝ)} {η ρ δ A B C : ℝ}
    (hD : (q u).totalDegree ≤ D) (hB : 1 ≤ B) (hz : generatorBalls b Ω η ρ B)
    (ha : ∀ e, ‖(τ.comp (algebraMap K F)) ((q u).coeff e)‖ ≤ Real.exp A)
    (hm : (((D:ℝ)+1)^Fintype.card (T × P) * Real.exp A) * B^D ≤ (2:ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < ℓ) (hc : 1 ≤ C) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ)
    (cost : (2 : ℝ) ^ H * (C * (2 * ℓ)) ^ J * (4 * (ℓ : ℝ) + 1) ^ d ≤ 2 ^ bits)
    (hd : J + d < bits) (hC : 2 * Real.pi ≤ C)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C)
    (hgrid : ∀ x, (∀ t, point x t (denom t) ≠ 0) →
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ →
      let p := fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)
      (∀ j : T × P, τ (point x j.1 j.2 / point x j.1 (denom j.1)) = b p j) ∧
      ∀ (z : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
        HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • z) i • v i) j)
          (∑ i, z i * eval (b (p + ∑ l, (t • z) l • v l))
            (MvPolynomial.map (τ.comp (algebraMap K F)) (W i j))) t) :
    let f := conjugatePolynomial (τ.comp (algebraMap K F)) (q u) b
    retainedJets Ω η ℓ H bits J v f ∧
    (∀ x, (∀ t, point x t (denom t) ≠ 0) → ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
      jetAtPoint denom W q (point x) u i = orbitBaseJet denom (point x) (mixedJetPoly W q u i)) ∧
    ∀ x, (∀ t, point x t (denom t) ≠ 0) →
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ →
      ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        τ (jetAtPoint denom W q (point x) u i) = holoMultiDeriv v i f
          (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)) / ∏ j, ((i j).factorial : ℂ) := by
  intro f
  have hs : ((q u).support.card : ℝ) ≤ ((D:ℝ)+1)^Fintype.card (T × P) := by
    exact_mod_cast Q484.Quant.supportCardBound (q u) hD
  have hmass : (∑ e ∈ (q u).support, ‖(τ.comp (algebraMap K F)) ((q u).coeff e)‖) ≤
      ((D:ℝ)+1)^Fintype.card (T × P) * Real.exp A := by
    refine (Finset.sum_le_sum (fun e _ => ha e)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (Real.exp_pos A).le
  refine ⟨polynomial_truncation _ _ _ hD hB hz
    ((mul_le_mul_of_nonneg_right hmass (pow_nonneg (zero_le_one.trans hB) _)).trans hm)
    hη hρ hδ hu hl hc hcut cost le_rfl hd v hC hdir,
    fun x hx i _ => jetAtPoint_on denom W q (point x) hx u i, ?_⟩
  intro x hx hx' i _
  obtain ⟨he,hder⟩ := hgrid x hx hx'
  have hg := (hz (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) (by linarith)).1
  exact jetAtChart τ denom W q (point x) hx b v _ he
    (fun j => hg j _ (Metric.mem_closedBall_self hρ.le)) hder u i

#print axioms hpRetainedChart
end Q484.Height
