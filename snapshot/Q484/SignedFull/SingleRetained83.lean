import Q484.SignedFull.SinglePhysicalJets83
import Q484.SignedFull.SingleStageDirection83
import Q484.HeightFull.ChosenStageBudget
open Filter
namespace Q484.HeightGrid
open Q484.Crystal Q484.FourierCut Q484.Height Q484.Height.MarkedProjection Q484.Smooth
open Q484.Scales Q484.Readout Q484.ChartPhysical Q484.Main Q484.QuantTheta Q484.Mixed Q484.CompareFull
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {d D : ℕ}
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K i)]

open Matrix MvPolynomial Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.Upper Q484.Signed Q484.Local Q484.Criterion Q484.Tensor Q484.Spectral Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
theorem rank83SingleRetained [∀ i, IsEmpty (K i)]
    (e : Fin d ≃ SingleCol I J) (f : Fin D ≃ Col I J)
    (n : ℕ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b)
    (E : EllipticChart K) (simple : ∀ z, E.S z = 0 → deriv E.S z ≠ 0)
    (zeros : ∀ z, E.S z = 0 → ∃ k, z = FW.period P k)
    (row col : J → I) (a : MarkIndex I J → ℤ) (depth k u v : ℕ)
    (hU : ∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w))
    (hd : 0 < d) (hk : 2 ≤ k) (hu : 41 ≤ u) (hv : 154 ≤ v) :
    let π := e.symm ∘ collapseCol ∘ f
    let h : RingHom.id ℂ (n:ℂ) ≠ 0 := by simpa using hn
    let b := chosenGeneratorChart E f (RingHom.id ℂ) n h Ω U hτ
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)],
    let R := smoothR m
    let Y := Multiplicative (Fin d → ZMod (m^k))
    ∃ (cut : Finset Y) (S : Set (Fin d → ℝ)) (η : ℝ),
      cut.card * ⌊R⌋₊^40 ≤ Fintype.card Y ∧
      (∀ x ∉ cut, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Sᶜ) ∧
      ∀ (P₀ loss C₀ : ℝ), (m:ℝ) ≤ P₀ → P₀*R^(u+v+50) ≤ (m:ℝ)^2 →
        loss ≤ (u:ℝ) → ((u+v+50:ℕ):ℝ) ≤ C₀ →
      let H := ⌈P₀*R^u*(R^2)^2⌉₊
      let bits := ⌈P₀*R^u*(R^2)^3⌉₊
      let ℓ := ⌈P₀*R^u*(R^2)^4*R^v⌉₊
      ∀ L : ℕ, 1 ≤ L → L ≤ m^depth → ∀ x₀ : MarkParam I J → Fin L,
      let z := fullPoint a (some x₀)
      let B := markedIncrementMatrix row col z (n:ℂ) h Ω U hτ
      let V := symbolDirections ((2 * Real.pi * Complex.I : ℂ) • ((singleMatrix B).submatrix e e)ᵀ)
      let fields := fun (i : Fin D) (j : ChosenGenerator I J) =>
        ∑ s, MvPolynomial.C (shearMatrix row col z s (f i)) *
          MvPolynomial.map (RingHom.id ℂ) (chosenGeneratorField (n:ℂ) E.g₂ s j)
      ∀ q : MvPolynomial (ChosenGenerator I J) ℂ, (q.totalDegree:ℝ) ≤ P₀*R^u →
        (∀ j, ‖q.coeff j‖ ≤ Real.exp (P₀*R^u)) →
      0 < ℓ ∧ ℓ ≤ m^2 ∧ ℓ*⌊R⌋₊^40 ≤ m^k ∧
      ((3*(ℓ*⌊R⌋₊^40):ℕ):ℝ) ≤ P₀*R^C₀ ∧
      retainedJets S η ℓ H bits (jetOrder m) V (fun y => eval (b (y ∘ π)) q) ∧
      (Fintype.card (JetIndex d (jetOrder m) × Y) : ℝ) * (1/2:ℝ)^bits ≤ (2:ℝ)^(-(P₀*R^loss)) ∧
      (2*(m:ℝ)^2+1)^d * 2^H ≤ (2:ℝ)^(P₀*R^C₀) ∧
        ∀ (x : Fin d → ℝ), 3 * η ≤ Metric.infDist x Sᶜ →
        let pt := fun j => (x j : ℂ)
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ jetOrder m →
          eval (b (pt ∘ π)) (mixedJetPoly (rank61SingleFields π fields) (fun _ : Unit => q) () i) =
          holoMultiDeriv V i (fun y => eval (b (y ∘ π)) q) pt / (∏ j, ((i j).factorial : ℂ)) := by
  intro π h b
  obtain ⟨C,_,region⟩ := rank83SinglePhysicalJets e f n hn Ω U hτ P ha hb E simple zeros hd (p:=1) le_rfl hv
  obtain ⟨A,dir⟩ := singleStageDirection83 e row col a depth Ω U hτ hU
  filter_upwards [region,dir,chosenStageBudget d k (max A 1) (Fintype.card (ChosenGenerator I J)) u v hk hu,
    (tendsto_natCast_atTop_atTop : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (max C 1))] with m hm direction budget large
  intro nz R Y
  obtain ⟨cut,S,η,δ,W,hbad,_,tube,inside,hδ,hη,hW,upper,_,balls,jets⟩ := hm k (by omega)
  refine ⟨cut,S,η,hbad,tube,?_⟩
  intro P₀ loss C₀ hP hsize hloss hC H bits ℓ L hl hL x₀ z B V fields q hD hq
  have hm₁ : 1 ≤ (m:ℝ) := (le_max_right C 1).trans large
  have Wm : W ≤ (m:ℝ)^(max A 1) := by
    rw [pow_one] at upper
    exact (upper.trans (max_le le_rfl ((le_max_left C 1).trans large))).trans
      (le_self_pow₀ hm₁ (by omega))
  obtain ⟨pos,side,vert,price,mass,trunc,cost,ord,err,size⟩ :=
    budget hP hsize hC hD le_rfl hW Wm direction.1
      (pow_le_pow_right₀ hm₁ (le_max_left A 1)) le_rfl hη hloss
  refine ⟨pos,side,vert,price,?_,err,size,jets row col z q⟩
  have hs : (q.support.card : ℝ) ≤ ((q.totalDegree:ℝ)+1)^Fintype.card (ChosenGenerator I J) := by
    exact_mod_cast Q484.Quant.supportCardBound q le_rfl
  have hp : 0 < ((smoothR m)^v)⁻¹ := inv_pos.mpr (pow_pos (smoothR_pos m) _)
  have hm' : (∑ j ∈ q.support, ‖(RingHom.id ℂ) (q.coeff j)‖) * W ^ q.totalDegree ≤ (2:ℝ)^H := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hW) _)) mass
    refine (Finset.sum_le_sum (fun j _ => hq j)).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
  have ht := polynomial_truncation (RingHom.id ℂ) q (fun y => b (y ∘ π)) le_rfl hW balls hm'
    (hp.trans_le hη) hp hδ inside pos direction.1 trunc cost le_rfl ord V direction.2.1
    (direction.2.2 L hl hL x₀ n h)
  have hid : conjugatePolynomial (RingHom.id ℂ) q (fun y => b (y ∘ π)) =
      (fun y => eval (b (y ∘ π)) q) := by
    funext y
    unfold conjugatePolynomial
    simp only [MvPolynomial.map_id, RingHom.id_apply]
  rw [hid] at ht
  exact ht
#print axioms rank83SingleRetained
end
end Q484.HeightGrid
