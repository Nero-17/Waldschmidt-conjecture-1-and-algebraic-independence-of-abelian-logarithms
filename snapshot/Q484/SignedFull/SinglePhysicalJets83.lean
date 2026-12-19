import Q484.HeightFull.Rank61SingleODE
import Q484.HeightFull.Rank61SinglePhysical
open Filter
namespace Q484.HeightGrid
open Q484.Crystal Q484.FourierCut Q484.Height Q484.Height.MarkedProjection Q484.Smooth
open Q484.Scales Q484.Readout Q484.ChartPhysical Q484.Main Q484.QuantTheta Q484.Mixed Q484.CompareFull
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {d D : ℕ}
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K i)]

open Matrix MvPolynomial Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper Q484.Signed Q484.Local Q484.Criterion Q484.Tensor Q484.Spectral Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
theorem rank83SinglePhysicalJets [∀ i, IsEmpty (K i)]
    (e : Fin d ≃ SingleCol I J) (f : Fin D ≃ Col I J)
    (n : ℕ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b)
    (E : EllipticChart K) (simple : ∀ z, E.S z = 0 → deriv E.S z ≠ 0)
    (zeros : ∀ z, E.S z = 0 → ∃ k, z = FW.period P k)
    {p v : ℕ} (hd : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v) :
    let π := fun j => e.symm (collapseCol (f j))
    let h : RingHom.id ℂ (n:ℂ) ≠ 0 := by simpa using hn
    let A := chosenGeneratorForms (H:=K) f (RingHom.id ℂ) n h Ω U hτ
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∃ (bad : Finset (Multiplicative (Fin d → ZMod (m^k)))) (S : Set (Fin d → ℝ)) (η δ W : ℝ),
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      (∀ x ∉ bad, ∀ i, E.S (A.z i (hpComplexCenter x ∘ π)) ≠ 0) ∧
      (∀ x ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Sᶜ) ∧
      (∀ x ∈ S, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ 1 ≤ W ∧ W ≤ max ((m:ℝ)^p) C ∧
      (∀ x : Fin d → ℝ, η < Metric.infDist x Sᶜ →
        ∀ i, E.S (A.z i ((fun j => (x j : ℂ)) ∘ π)) ≠ 0) ∧
      generatorBalls (fun y => chosenGeneratorChart E f (RingHom.id ℂ) n h Ω U hτ (y ∘ π))
        S η ((smoothR m)^v)⁻¹ W ∧
      ∀ (row col : J → I) (z : MarkParam I J → ℂ) (q : MvPolynomial (ChosenGenerator I J) ℂ),
        let b := chosenGeneratorChart E f (RingHom.id ℂ) n h Ω U hτ
        let B := markedIncrementMatrix row col z (n:ℂ) h Ω U hτ
        let V := symbolDirections ((2 * Real.pi * Complex.I : ℂ) • ((singleMatrix B).submatrix e e)ᵀ)
        let fields := fun (i : Fin D) (j : ChosenGenerator I J) =>
          ∑ s, MvPolynomial.C (shearMatrix row col z s (f i)) *
            MvPolynomial.map (RingHom.id ℂ) (chosenGeneratorField (n:ℂ) E.g₂ s j)
        ∀ (x : Fin d → ℝ), 3 * η ≤ Metric.infDist x Sᶜ →
        let pt := fun j => (x j : ℂ)
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
          eval (b (pt ∘ π)) (mixedJetPoly (rank61SingleFields π fields) (fun _ : Unit => q) () i) =
          holoMultiDeriv V i (fun y => eval (b (y ∘ π)) q) pt / (∏ j, ((i j).factorial : ℂ)) := by
  intro π h A
  obtain ⟨C,hC,region⟩ := rank61SinglePhysical e f n hn Ω U hτ P ha hb E simple zeros hd hp hv
  refine ⟨C,hC,?_⟩
  filter_upwards [region] with m hm
  intro k hk nz
  obtain ⟨bad,S,η,δ,W,hbad,hout,htube,hδ,hpos,hη,hW,hupper,safe,balls⟩ := hm k hk
  refine ⟨bad,S,η,δ,W,hbad,hout,htube,hδ,hpos,hη,hW,hupper,safe,balls,?_⟩
  intro row col z q b B V fields x hx pt i hi
  have he : 0 < η := (inv_pos.mpr (pow_pos (smoothR_pos m) v)).trans_le hη
  have hs := safe x (by linarith only [he,hx])
  have analytic := rank61SingleAnalytic f E (RingHom.id ℂ) n h Ω U hτ (pt ∘ π) hs
  exact (rank61SingleODE f e row col E (n:ℂ) E.g₂ (RingHom.id ℂ) h Ω U hτ rfl z pt
    q (jetOrder m) hs analytic i hi).symm

#print axioms rank83SinglePhysicalJets
end
end Q484.HeightGrid
