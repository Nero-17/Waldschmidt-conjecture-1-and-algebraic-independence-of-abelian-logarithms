import Q484.JointCrystal.PairChartPhysicalN7
import Q484.Readout.StationSeries
namespace Q484.MovingCompare
open Q484.Criterion Q484.Upper Q484.Spectral Q484.Quant Q484.Tensor Q484.Readout Q484.Local Q484.Arch Q484.Mixed Q484.Smooth Q484.CompareFull Matrix MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

theorem pairChartPhaseN7 {k d m N J₀ bad : ℕ} [NeZero N]
    {β G K σ : Type} [Fintype β] [Fintype σ]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [NumberField K]
    (τ : K →ₐ[ℚ] ℂ) (ζ : Kˣ) (hζ : τ (ζ : K) = ZMod.stdAddChar (1 : ZMod N))
    (label : G ≃ (Fin d → ZMod N)) (hm : ∀ x y, label (x*y) = label x + label y)
    (V : Matrix (Fin d) (Fin d) ℂ)
    (skipped : Finset G) (budget : Fintype.card (JetIndex d J₀) * skipped.card ≤ bad)
    (i : K) (hi : τ i = Complex.I)
    (P Z : BoundedFrequency d m → MvPolynomial σ ℂ) (M bits D : ℕ)
    (hd : ∀ u, (P u).totalDegree + M * (Z u).totalDegree ≤ D)
    {B R W η H r ε : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ u (z : σ → ℂ), (∀ j, ‖z j‖ = 1) → ‖eval z (P u)‖ ≤ B)
    (hZ : ∀ u (z : σ → ℂ), (∀ j, ‖z j‖ = 1) → ‖eval z (Z u)‖ ≤ R)
    (hη : 0 < η) (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (z : G → (Fin d → ℂ) → σ → ℂ)
    (f h t : BoundedFrequency d m → G → (Fin d → ℂ) → ℂ)
    (good : ∀ u g, g ∉ skipped → ∀ (v : Fin d → ℂ), (∀ j, ‖v j‖ = 1) →
      (∀ j, ‖z g v j‖ ≤ W) ∧ 4 * η ≤ ‖h u g v‖ ∧ ‖t u g v‖ ≤ H * (2 * η)^M ∧
      8 * ‖eval (z g v) (Z u)‖ ≤ (M : ℝ) ∧
      eval (z g v) (P u) = (f u g v * h u g v ^ M - t u g v) / h u g v ^ M ∧
      2 / (2 : ℝ)^bits * (((D : ℝ) + 1)^Fintype.card σ * W^D) +
        (H * Real.exp ‖eval (z g v) (Z u)‖ + 2 * ‖f u g v‖) * (1 / 2 : ℝ)^M ≤ ε)
    (a : G → MvPolynomial σ K → (Fin d → ℕ) → K)
    (ha : ∀ g, g ∉ skipped → ∀ q (v : Fin d → ℂ), (∀ j, ‖v j‖ = 1) →
      HasSum (fun α => τ (a g q α) * (r : ℂ)^(∑ l, α l) * ∏ l, v l ^ α l)
        (eval (z g v) (MvPolynomial.map τ.toRingHom q))) :
    (∀ u : BoundedFrequency d m, ∀ g ∉ skipped, ∀ v : Fin d → ℂ, (∀ j, ‖v j‖ = 1) →
      f u g v * Complex.exp (eval (z g v) (Z u) -
        ∑ j, (V *ᵥ (fun l => -(u.val l : ℂ))) j * ((r : ℂ) * v j)) =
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
  refine pairChartPhysicalN7 (k:=k) (β:=β) τ ζ hζ label hm V skipped budget i hi
    P Z M bits D hd hB hW hP hZ hη hr hr' hε z f h t good a ha ?_
  intro u g hg v hv
  let ψ := fun x : G =>
    ZMod.stdAddChar (dotProduct (fun j => -(u.val j : ZMod N)) (label x))
  let w := fun _ : G => V *ᵥ (fun l => -(u.val l : ℂ))
  have he : f u g v * Complex.exp (eval (z g v) (Z u)) =
      ψ g * Complex.exp (∑ j, w g j * ((r : ℂ) * v j)) := by
    unfold ψ w
    rw [← phase u g hg v hv, mul_assoc, ← Complex.exp_add, sub_add_cancel]
  rw [he]
  exact Q484.Readout.stationSeries ψ w g r v

#print axioms pairChartPhaseN7
end Q484.MovingCompare
