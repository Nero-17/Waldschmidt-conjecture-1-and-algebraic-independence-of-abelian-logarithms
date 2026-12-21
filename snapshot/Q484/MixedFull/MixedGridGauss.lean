import Q484.MixedFull.MixedGridReceive
import Q484.Local.DiscCoefficient
import Q484.ReceivingFull.MixedGauss
import Q484.QuantFull.PureReceive


open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial NumberField IsDedekindDomain
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra K F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (v : ↥(primesOverFinset place (𝓞 F)))

open Q484.QuantTheta Q484.Main Q484.CompareFull Q484.Arch

theorem mixedGridPolynomial_gauss {dim n l N : ℕ} [NeZero N] {T ρ : Type} [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (A J : ℕ)
    (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) (j : Fin l → ℕ)
    (hj : (∑ i, j i) ≤ J) (B : ℝ)
    {δ H M : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 1 ≤ H)
    (hx : ‖algebraMap F (receiveField F p place v) ((y.1.val : F) / N)‖ ≤ 1)
    (hb : ∀ (keep : mixedKeep C (fun i => (gridBlock 0 label y (i.map e)).1))
      (r : Option (Fin dim)) (t : ρ) (m : Fin n → ℕ),
      ‖algebraMap F (receiveField F p place v)
        (sectionJet C D (gridBlock 0 label y (r.map e)).1 (keep r) (C.coord t) m)‖ *
        δ ^ (∑ i, m i) ≤ H)
    (hq : ∀ m, ‖algebraMap F (receiveField F p place v) (q.coeff m)‖ ≤ M)
    (hcost : M * H ^ q.totalDegree / δ ^ (A+J) ≤ (2 : ℝ)^B)
    (m : (Fin n ⊕ T) →₀ ℕ) :
    ‖algebraMap F (receiveField F p place v)
      ((mixedGridPolynomial e h C D label y A (max J (∑ i, j i)) q j).coeff m)‖ ≤ (2 : ℝ)^B := by
  refine mixedGridPolynomial_receive p place v e h C D label y A J q j hj B ?_ m
  intro a
  rw [← MvPolynomial.coeff_map,discJet_map]
  have hp := mixedLetterGauss e h C D _ (fun i => (gridBlock 0 label y (i.map e)).1)
    (algebraMap F (receiveField F p place v)) hd.le hd1 hH hx hb (receive_ultra F p place v) q hq
  exact (discCoefficient h _ _ A J (receive_ultra F p place v) hd hd1 hx hp j a).trans hcost

theorem pureColumn_coeff_receive {n dim l N m J : ℕ} [NeZero N] {T V : Type} [Fintype T] [DecidableEq T]
    {A : AbelianVariety K} {E : VectorExtension A}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (w : BoundedFrequency l m) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (y : FullGrid (Fin n ⊕ T) N) (P : (Fin l → ℕ) → MvPolynomial V F)
    (B : ℝ) (hb : ∀ k, (∑ i, k i) ≤ J → ∀ a,
      ‖algebraMap F (receiveField F p place v) ((P k).coeff a)‖ ≤ B)
    (j : Fin l → ℕ) (hj : (∑ i, j i) ≤ J) (a : V →₀ ℕ) :
    ‖algebraMap F (receiveField F p place v)
      ((Q484.Mixed.jetConvolution P (fun i => MvPolynomial.C (torusJet (pureColumnValue e label y)
        (pureColumnFreq e ιe w) (fun i => (pureColumnWeight e ιe w i : F)) i)) j).coeff a)‖ ≤
      B * (p : ℝ)^J := by
  have hB := (norm_nonneg _).trans (hb j hj a)
  rw [Q484.Mixed.jetConvolution,coeff_sum,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  rw [mul_comm (P (j-i)),coeff_C_mul,map_mul,norm_mul,mul_comm ‖_‖]
  have ht : (∑ t, i t) ≤ J :=
    (Finset.sum_le_sum (fun t _ => (Finset.mem_Iic.mp hi) t)).trans hj
  have hs : (∑ t, (j-i) t) ≤ J :=
    (Finset.sum_le_sum (fun t _ => Nat.sub_le (j t) (i t))).trans hj
  exact mul_le_mul (hb _ hs a) (pureColumn_norm e ιe w label y
    (algebraMap F (receiveField F p place v)) (Fact.out : p.Prime)
    (receive_norm_cast F p place v) i ht) (norm_nonneg _) hB

end Q484.Mixed
