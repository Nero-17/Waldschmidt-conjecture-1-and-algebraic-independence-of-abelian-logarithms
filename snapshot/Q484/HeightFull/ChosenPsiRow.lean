import Q484.HeightFull.ChosenPsiHoloNode
import Q484.HeightFull.ChosenShiftedModels
namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height Q484.FourierCut MvPolynomial Filter Topology
open Q484.ChartPhysical Q484.Arch Q484.CompareFull Q484.Smooth Q484.Readout Q484.Main
open Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

theorem chosenPsiRow {F I J A T : Type} [Field F] [Fintype A]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {N : ℕ} [NeZero N]
    {d D ℓ H bits order m R : ℕ}
    (e : Fin d ≃ Col I J) (row col : J → I)
    (act : CoordinateAut (Col I J) N) (perm : Equiv.Perm ((Multiplicative (Fin d → ZMod N))))
    (W : Col I J → A → MvPolynomial A F) (point : (Multiplicative (Fin d → ZMod N)) → A → F)
    (τ : F →+* ℂ) (x : MarkParam I J → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ)
    (b : (Fin d → ℂ) → A → ℂ) (v : Fin d → Fin d → ℂ)
    {Ω : Set (Fin d → ℝ)} {η ρ δ B C mass : ℝ}
    (hB : 1 ≤ B) (hz : generatorBalls b Ω η ρ B)
    (hm : (((D:ℝ)+1)^Fintype.card A * mass) * B^D ≤ (2:ℝ)^H)
    (hη : 0 < η) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hu : ∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ)
    (hl : 0 < ℓ) (hc : 1 ≤ C) (hcut : 8 * ((bits : ℝ) / ρ + 2 * bits / η) ≤ ℓ)
    (cost : (2 : ℝ) ^ H * (C * (2 * ℓ)) ^ order * (4 * (ℓ : ℝ) + 1) ^ d ≤ 2 ^ bits)
    (hd : order + d < bits) (hC : 2 * Real.pi ≤ C)
    (hdir : ∀ i, (∑ j, ‖v i j‖) * (2 * Real.pi) ≤ C) (hmass : 0 ≤ mass)
    (chart excluded : Finset ((Multiplicative (Fin d → ZMod N))))
    (hc₀ : chart.card * R^40 ≤ Fintype.card ((Multiplicative (Fin d → ZMod N))))
    (ht : excluded.card * R^40 ≤ Fintype.card ((Multiplicative (Fin d → ZMod N))))
    {ε W₀ : ℝ} (hε : (Fintype.card (JetIndex d order × ((Multiplicative (Fin d → ZMod N)))):ℝ)*(1/2:ℝ)^bits ≤ ε)
    (hW : (2*(m:ℝ)^2+1)^d * 2^H ≤ W₀)
    (htube : ∀ y ∉ excluded, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) Ωᶜ)
    (hgrid : ∀ y ∉ chart, let u := act (y.toAdd ∘ e.symm)
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (u ∘ e))) Ωᶜ →
      let p := fun j => (Q484.FourierCut.gridPoint (residuePoint (u ∘ e)) j : ℂ)
      (∀ j, τ (point (perm y) j) = b p j) ∧
      ∀ (w : Fin d → ℂ) j, ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => b (p + ∑ i, (a • w) i • v i) j)
        (∑ i, w i * ∑ s, shearMatrix row col (τ ∘ x) s (e i) *
          eval (b (p + ∑ l, (t • w) l • v l)) (MvPolynomial.map τ (W s j))) t) :
    let p := MvPolynomial.map (eval x) (chosenPsiCut terms q index c cut)
    p.totalDegree ≤ D → (∀ j, ‖τ (p.coeff j)‖ ≤ mass) →
    ∃ (chart omitted : Finset ((Multiplicative (Fin d → ZMod N)))) (S : Set (Fin d → ℝ)) (η : ℝ) (H bits : ℕ) (f : (Fin d → ℂ) → ℂ),
    chart.card * R^40 ≤ Fintype.card ((Multiplicative (Fin d → ZMod N))) ∧ omitted.card * R^40 ≤ Fintype.card ((Multiplicative (Fin d → ZMod N))) ∧
    retainedJets S η ℓ H bits order v f ∧
    (Fintype.card (JetIndex d order × ((Multiplicative (Fin d → ZMod N)))):ℝ)*(1/2:ℝ)^bits ≤ ε ∧
    (2*(m:ℝ)^2+1)^d * 2^H ≤ W₀ ∧
    (∀ y ∉ omitted, 3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint y.toAdd)) Sᶜ) ∧
    ∀ y ∉ chart, let u := act (y.toAdd ∘ e.symm)
      3 * η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint (u ∘ e))) Sᶜ →
      ∀ k : Fin d → ℕ, (∑ j, k j) ≤ order →
        τ (eval x (jetCut ((chosenPsiSeries e row col W (point (perm y)) terms q index k).layer c) cut)) =
        holoMultiDeriv v k f (fun j => (Q484.FourierCut.gridPoint (residuePoint (u ∘ e)) j : ℂ)) / ∏ j, ((k j).factorial : ℂ) := by
  intro p hD ha
  have hr := chosenPsiRetained τ x terms q index c cut b v hB hz hm hη hρ hδ hu hl hc hcut cost hd hC hdir hmass hD ha
  refine ⟨chart,excluded,Ω,η,H,bits,conjugatePolynomial τ p b,hc₀,ht,hr,hε,hW,htube,?_⟩
  intro y hy u hv k _
  obtain ⟨hx,hder⟩ := hgrid y hy hv
  have hg := (hz (Q484.FourierCut.gridPoint (residuePoint (u ∘ e))) (by linarith only [hv,hη])).1
  exact chosenPsiHoloNode e row col W (point (perm y)) terms q index c cut k τ x b v _ hx
    (fun j => hg j _ (Metric.mem_closedBall_self hρ.le)) hder
#print axioms chosenPsiRow
end Q484.HeightGrid

