import Q484.JointCrystal.PairRealFixedErrorN7
import Q484.Arch.ChartPolynomial
open Filter Topology
namespace Q484.JointCrystal
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Tensor Q484.Readout Q484.Local Q484.Arch Q484.Mixed Q484.Smooth Q484.CompareFull Matrix MvPolynomial
open scoped Classical
set_option maxHeartbeats 2500000
variable {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
theorem pairRealDistinguishedN7 {k m J₀ bad : ℕ}
    {β K L σ : Type} [Fintype β] [Fintype σ]
    [Field K] [NumberField K] [Field L] [Algebra L K]
    (τ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ ζ = Complex.exp (2 * Real.pi * Complex.I / N))
    (χ₀ : G → G →* Kˣ)
    (chars : ∀ y z : G, (χ₀ y z : K) = ζ ^ (∑ i, y.toAdd i * z.toAdd i).val)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (skipped : Finset G) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    (i : L) (hi : (τ.toRingHom.comp (algebraMap L K)) i = Complex.I)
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
    (a : G → MvPolynomial σ L → (Fin d → ℕ) → K)
    (ha : ∀ g, g ∉ skipped → ∀ q, ∀ᶠ v in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun α => τ (a g q α) * ∏ l, v l ^ α l)
        (eval (z g v) (MvPolynomial.map (τ.toRingHom.comp (algebraMap L K)) q)))
    (hol : ∀ g, g ∉ skipped → ∀ q : MvPolynomial σ L, ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      DifferentiableOn ℂ (fun x : ℂ => eval (z g (x • v)) (MvPolynomial.map (τ.toRingHom.comp (algebraMap L K)) q))
        (Metric.ball 0 R₀)) :
    (∀ u : BoundedFrequency d m, ∀ g ∉ skipped, ∀ v : Fin d → ℂ, ‖v‖ ≤ r →
      f u g v * Complex.exp (eval (z g v) (Z u) -
        ∑ j, (V *ᵥ (fun l => -(u.val l : ℂ))) j * v j) =
        ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) g.toAdd)) →
    ∃ q : BoundedFrequency d m → MvPolynomial σ L,
      (∀ u, (q u).totalDegree ≤ D ∧
        (∀ e, ∃ l n : ℤ, (2 : L)^bits * (q u).coeff e = (l : L) + (n : L) * i) ∧
        (∀ ψ : L →+* ℂ, (∑ e ∈ (q u).support, ‖ψ ((q u).coeff e)‖) ≤
          ((D : ℝ)+1)^Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ)^bits))) ∧
      ∀ (s : Fin k × β) u, ∃ A E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        (productJet J₀ (fun g => a g (q u))).map τ.toRingHom =
          frequencyIdeal τ.toRingHom (fun _ => χ₀) (fun _ => Multiplicative.toAdd)
            (fun _ => Multiplicative.toAdd.bijective) (fun _ => V) J₀ s u + A + E ∧
        A.rank ≤ bad ∧ (∀ i : JetIndex d J₀ × G, i.2 ∉ skipped → ∀ j, A i j = 0) ∧
        ∀ x y, ‖E x y‖ ≤ ε / r^J₀ := by
  intro phase
  have supply := fun u : BoundedFrequency d m =>
    chart_polynomial (τ.toRingHom.comp (algebraMap L K)) i hi (P u) (Z u) M bits D
      (hd u) hB hW (hP u) (hZ u)
  choose q hq using supply
  refine ⟨q, fun u => ⟨(hq u).1, (hq u).2.1, (hq u).2.2.1⟩, ?_⟩
  refine pairRealFixedErrorN7 (k₀ := k) (Copies := β) τ ζ hζ h₀ χ₀ chars V
    (fun u g => a g (q u))
    (fun u g v => eval (z g v) (MvPolynomial.map (τ.toRingHom.comp (algebraMap L K)) (q u)))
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

#print axioms pairRealDistinguishedN7
end Q484.JointCrystal
