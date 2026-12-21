import Q484.HeightFull.ChosenPsiRow
import Q484.HeightFull.ChosenPsiHoloShear
import Q484.HeightFull.ChosenGeneratorODE
namespace Q484.HeightGrid
open Q484.Mixed Q484.Crystal Q484.Height Q484.FourierCut MvPolynomial Filter Topology
open Q484.ChartPhysical Q484.Arch Q484.CompareFull Q484.Smooth Q484.Readout Q484.Main
open Q484.Signed Q484.Local Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

open Q484.Height.MarkedProjection Matrix
theorem chosenGeneratorRow {F I J T B₀ : Type} {K : B₀ → Type} [Field F] [Fintype I]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    {N : ℕ} [NeZero N]
    {d D ℓ H bits order m R : ℕ}
    (e : Fin d ≃ Col I J) (row col : J → I)
    (act : CoordinateAut (Col I J) N) (perm : Equiv.Perm ((Multiplicative (Fin d → ZMod N))))
    (E : EllipticChart K) (n g₂ : F) (τ : F →+* ℂ) (hn : τ n ≠ 0)
    (Ω₀ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (hg : τ g₂ = E.g₂)
    (point : Multiplicative (Fin d → ZMod N) → ChosenGenerator I J → F)
    (x : MarkParam I J → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial (ChosenGenerator I J) F)
    (index : ∀ h, T → Fin h → MarkParam I J) (c : I → F) (cut : ℕ)
    {Ω : Set (Fin d → ℝ)} {η ρ δ B C mass : ℝ} :
    let b := chosenGeneratorChart E e τ n hn Ω₀ U hτ
    let M := (2 * Real.pi * Complex.I : ℂ) • ((markedIncrementMatrix row col (τ ∘ x) (τ n) hn Ω₀ U hτ).submatrix e e)ᵀ
    let v := symbolDirections M
    let W := chosenGeneratorField (I:=I) (J:=J) n g₂
    ∀ (hB : 1 ≤ B) (hz : generatorBalls b Ω η ρ B)
    (hm : (((D:ℝ)+1)^Fintype.card (ChosenGenerator I J) * mass) * B^D ≤ (2:ℝ)^H)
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
      ∀ i, E.S (chosenArguments e (τ n) hn Ω₀ U.det hτ p (chosenAxis i 0)) ≠ 0),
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
  intro b M v W hB hz hm hη hρ hδ hu hl hc hcut cost hd hC hdir hmass chart excluded hc₀ ht ε W₀ hε hW htube hgrid
  refine chosenPsiRow e row col act perm W point τ x terms q index c cut b v hB hz hm hη hρ hδ hu hl hc hcut cost hd hC hdir hmass chart excluded hc₀ ht hε hW htube ?_
  intro y hy u hv p
  obtain ⟨hx,hs⟩ := hgrid y hy hv
  refine ⟨hx,?_⟩
  intro w j
  filter_upwards [chosenGeneratorODE E e row col (τ ∘ x) τ n g₂ hn Ω₀ U hτ p hg hs w j] with t ht'
  rw [chosenShearDerivativeSum e row col (τ ∘ x) w
    (fun s => eval (b (p + ∑ l, (t • w) l • v l)) (MvPolynomial.map τ (W s j)))]
  exact ht'
#print axioms chosenGeneratorRow
end Q484.HeightGrid

