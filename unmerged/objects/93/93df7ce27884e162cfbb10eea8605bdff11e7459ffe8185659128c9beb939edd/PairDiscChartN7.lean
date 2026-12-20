import Q484.JointCrystal.PairDiscPhysicalN7
import Q484.Arch.ChartPolynomial
open Filter Topology
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Tensor Q484.Readout Q484.Local Q484.Arch Q484.Mixed Q484.Smooth Q484.CompareFull Matrix MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

theorem pairDiscChartN7 {k d m N J₀ bad : ℕ} [NeZero N]
    {β G K σ : Type} [Fintype β] [Fintype σ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (ζ : Kˣ) (hζ : τ (ζ : K) = ZMod.stdAddChar (1 : ZMod N))
    (label : G ≃ (Fin d → ZMod N)) (hm : ∀ x y, label (x*y) = label x + label y)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (skipped : Finset G) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    (i : K) (hi : τ i = Complex.I)
    (P Z : BoundedFrequency d m → MvPolynomial σ ℂ) (M bits D : ℕ)
    (hd : ∀ u, (P u).totalDegree + M * (Z u).totalDegree ≤ D)
    {B R W η H r ε R₀ : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ u (z : σ → ℂ), (∀ j, ‖z j‖ = 1) → ‖eval z (P u)‖ ≤ B)
    (hZ : ∀ u (z : σ → ℂ), (∀ j, ‖z j‖ = 1) → ‖eval z (Z u)‖ ≤ R)
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε) (hrR : r < R₀)
    (z : G → (Fin d → ℂ) → σ → ℂ)
    (f h t : BoundedFrequency d m → G → (Fin d → ℂ) → ℂ)
    (good : ∀ u g, g ∉ skipped → ∀ (v : Fin d → ℂ), ‖v‖ ≤ r →
      (∀ j, ‖z g v j‖ ≤ W) ∧ 4 * η ≤ ‖h u g v‖ ∧ ‖t u g v‖ ≤ H * (2 * η)^M ∧
      8 * ‖eval (z g v) (Z u)‖ ≤ (M : ℝ) ∧
      eval (z g v) (P u) = (f u g v * h u g v ^ M - t u g v) / h u g v ^ M ∧
      2 / (2 : ℝ)^bits * (((D : ℝ) + 1)^Fintype.card σ * W^D) +
        (H * Real.exp ‖eval (z g v) (Z u)‖ + 2 * ‖f u g v‖) * (1 / 2 : ℝ)^M ≤ ε)
    (a : G → MvPolynomial σ K → (Fin d → ℕ) → K)
    (ha : ∀ g, g ∉ skipped → ∀ q, ∀ᶠ v in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun α => τ (a g q α) * ∏ l, v l ^ α l)
        (eval (z g v) (MvPolynomial.map τ.toRingHom q)))
    (hol : ∀ g, g ∉ skipped → ∀ q : MvPolynomial σ K, ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      DifferentiableOn ℂ (fun x : ℂ => eval (z g (x • v)) (MvPolynomial.map τ.toRingHom q))
        (Metric.ball 0 R₀)) :
    (∀ u : BoundedFrequency d m, ∀ g ∉ skipped, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      f u g v * Complex.exp (eval (z g v) (Z u) -
        ∑ j, (V *ᵥ (fun l => -(u.val l : ℂ))) j * v j) =
        ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) (label g))) →
    ∃ q : BoundedFrequency d m → MvPolynomial σ K,
      (∀ u, (q u).totalDegree ≤ D ∧
        (∀ e, ∃ l n : ℤ, (2 : K)^bits * (q u).coeff e = (l : K) + (n : K) * i) ∧
        (∀ ψ : K →+* ℂ, (∑ e ∈ (q u).support, ‖ψ ((q u).coeff e)‖) ≤
          ((D : ℝ)+1)^Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ)^bits))) ∧
      ∃ χ : G → G →* Kˣ, (∀ x g, χ x g = ζ ^ (dotProduct (label x) (label g)).val) ∧
      ∀ (s : Fin k × β) u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        (productJet J₀ (fun g => a g (q u))).map τ.toRingHom =
          frequencyIdeal τ.toRingHom (fun _ : Fin k × β => χ) (fun _ => label)
            (fun _ => label.bijective) (fun _ => V) J₀ s u + A + E ∧
        A.rank ≤ bad ∧ ∀ x y, ‖E x y‖ ≤ ε / r^J₀ := by
  intro phase
  have supply := fun u : BoundedFrequency d m =>
    chart_polynomial τ.toRingHom i hi (P u) (Z u) M bits D (hd u) hB hW (hP u) (hZ u)
  choose q hq using supply
  refine ⟨q, fun u => ⟨(hq u).1, (hq u).2.1, (hq u).2.2.1⟩, ?_⟩
  refine pairDiscPhysicalN7 (k:=k) (β:=β) τ ζ hζ label hm V
    (fun u g => a g (q u)) (fun u g v => eval (z g v) (MvPolynomial.map τ.toRingHom (q u)))
    skipped budget hr hr' hrR hε (fun u g hg => ha g hg (q u)) ?_ ?_
  · intro u g hg v hv
    apply (hol g hg (q u) v hv).sub
    simp only [Pi.smul_apply, smul_eq_mul]
    fun_prop
  · intro u g hg v hv
    obtain ⟨hw, hh, hu, hz, he, hbudget⟩ := good u g hg v hv
    dsimp only
    rw [← phase u g hg v hv, mul_assoc, ← Complex.exp_add, sub_add_cancel]
    exact ((hq u).2.2.2 _ _ _ _ η H hw hη hh hu hz he).trans hbudget

#print axioms pairDiscChartN7
end Q484.MovingCompare
