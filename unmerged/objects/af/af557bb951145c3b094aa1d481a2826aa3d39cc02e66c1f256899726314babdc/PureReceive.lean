import Q484.QuantFull.PureColumn
import Q484.QuantFull.TorusReceive
import Q484.MixedFull.JetConvolution
import Q484.MixedFull.TorusJetWeight
import Q484.MixedFull.TorusJet

open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.CompareFull Q484.General
open MvPolynomial
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {n dim l N m J : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {K F L : Type} [Field F] [Field K] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (w : BoundedFrequency l m)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (b : Fin n ⊕ T → ZMod N) (y : FullGrid (Fin n ⊕ T) N)

theorem pureColumn_shift :
    pureColumnValue e label (markAddEquiv b y) = pureColumnValue e label y := rfl

theorem pureColumn_pow (t : Fin dim × T) :
    (pureColumnValue e label y t : F)^N = 1 :=
  gridRoot_pow label (y.1, y.2.2 (e t.1), y.2.2) t.2

theorem pureColumn_degree {V : Type} (P : (Fin l → ℕ) → MvPolynomial V F)
    {D : ℕ} (hP : ∀ j, (∑ i, j i) ≤ J → (P j).totalDegree ≤ D)
    (j : Fin l → ℕ) (hj : (∑ i, j i) ≤ J) :
    (Q484.Mixed.jetConvolution P (fun i => C (torusJet (pureColumnValue e label y)
      (pureColumnFreq e ιe w) (fun i => (pureColumnWeight e ιe w i : F)) i)) j).totalDegree ≤ D := by
  refine (jetConvolution_degree _ _ (A := D) (B := 0) (j := j)
    (fun k hk => hP k ((Finset.sum_le_sum (fun i _ => hk i)).trans hj))
    (fun _ _ => by simp)).trans (Nat.add_zero D).le

variable [NormedField L] [CharZero L] [IsUltrametricDist L]

theorem pureColumn_norm (embed : F →+* L) {p : ℕ} (hp : p.Prime)
    (hpv : ‖(p : L)‖ = (p:ℝ)⁻¹) (j : Fin l → ℕ) (hj : (∑ i, j i) ≤ J) :
    ‖embed (torusJet (pureColumnValue e label y) (pureColumnFreq e ιe w)
      (fun i => (pureColumnWeight e ιe w i : F)) j)‖ ≤ (p:ℝ)^J := by
  have pn : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hr : 0 < (p:ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans pn)
  have hr1 := inv_lt_one_of_one_lt₀ pn
  letI : NontriviallyNormedField L :=
    { (inferInstance : NormedField L) with non_trivial := ⟨(p : L)⁻¹, by
        rw [norm_inv, hpv, inv_inv]; exact pn⟩ }
  have hrad : ((p:ℝ)⁻¹)^(p-1) ≤ ‖(p:L)‖ := by
    rw [hpv]
    have htwo := hp.two_le
    simpa using pow_le_pow_of_le_one hr.le hr1.le (show 1 ≤ p-1 by omega)
  have ht (t : Fin dim × T) : ‖embed (pureColumnValue e label y t : F)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne N)).mp
    rw [← norm_pow, ← map_pow, pureColumn_pow, map_one, norm_one, one_pow]
  simp only [torusJet, map_mul, map_prod, map_zpow₀, map_div₀, map_pow, map_natCast, map_intCast]
  rw [norm_mul, norm_prod]
  simp only [norm_zpow, ht, one_zpow, Finset.prod_const_one, one_mul]
  refine torusJetWeight_bound hp (hpv.trans_lt hr1) hr hr1.le hrad pn.le
    (fun i => (pureColumnWeight e ιe w i : L)) ?_ j hj
  intro i
  rw [mul_inv_cancel₀ (zero_lt_one.trans pn).ne']
  exact IsUltrametricDist.norm_intCast_le_one L _

theorem constantJetReceive {V : Type} (embed : F →+* L) (point : V → L)
    (a t : (Fin l → ℕ) → F) (P : (Fin l → ℕ) → MvPolynomial V F) {ε H B : ℝ}
    (ht : ∀ i, (∑ k, i k) ≤ J → ‖embed (t i)‖ ≤ B) :
    let φ := (eval point).comp (MvPolynomial.map embed)
    (∀ j, (∑ i, j i) ≤ J → ‖embed (a j) - φ (P j)‖ ≤ ε ∧ ‖φ (P j)‖ ≤ H) →
    ∀ j, (∑ i, j i) ≤ J →
      ‖embed (Q484.Mixed.jetConvolution a t j) -
        φ (Q484.Mixed.jetConvolution P (fun i => C (t i)) j)‖ ≤ ε * B ∧
      ‖φ (Q484.Mixed.jetConvolution P (fun i => C (t i)) j)‖ ≤ H * B := by
  intro φ ha j hj
  have hc (i : Fin l → ℕ) : φ (C (t i)) = embed (t i) := by simp [φ]
  have hnorm (i : Fin l → ℕ) (hi : i ≤ j) : ‖embed (t i)‖ ≤ B :=
    ht i ((Finset.sum_le_sum (fun k _ => hi k)).trans hj)
  have hB : 0 ≤ B := (norm_nonneg _).trans (ht j hj)
  have hε := (norm_nonneg _).trans (ha j hj).1
  have hH := (norm_nonneg _).trans (ha j hj).2
  constructor
  · refine (jetConvolution_close embed φ a t P (fun i => C (t i))
      (A := H) (B := B) (δ := 0) (ε := ε) (j := j)
      (fun i hi => ha i ((Finset.sum_le_sum (fun k _ => hi k)).trans hj))
      (fun i hi => ⟨by rw [hc, sub_self, norm_zero], hnorm i hi⟩)).trans ?_
    exact max_le le_rfl (by rw [mul_zero]; exact mul_nonneg hε hB)
  · simp only [Q484.Mixed.jetConvolution, map_sum, map_mul, hc]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro i hi
    rw [norm_mul]
    exact mul_le_mul (ha (j-i) ((Finset.sum_le_sum (fun k _ => Nat.sub_le (j k) (i k))).trans hj)).2
      (hnorm i (Finset.mem_Iic.mp hi)) (norm_nonneg _) hH

theorem pureColumnReceive {V : Type} (embed : F →+* L) (point : V → L)
    {p : ℕ} (hp : p.Prime) (hpv : ‖(p : L)‖ = (p:ℝ)⁻¹)
    (a : (Fin l → ℕ) → F) (P : (Fin l → ℕ) → MvPolynomial V F) {ε H : ℝ} :
    let φ := (eval point).comp (MvPolynomial.map embed)
    let t := fun x => torusJet (pureColumnValue e label x) (pureColumnFreq e ιe w)
      (fun i => (pureColumnWeight e ιe w i : F))
    (∀ j, (∑ i, j i) ≤ J → ‖embed (a j) - φ (P j)‖ ≤ ε ∧ ‖φ (P j)‖ ≤ H) →
    ∀ j, (∑ i, j i) ≤ J →
      ‖embed (Q484.Mixed.jetConvolution a (t y) j) -
        φ (Q484.Mixed.jetConvolution P (fun i => C (t (markAddEquiv b y) i)) j)‖ ≤ ε * (p:ℝ)^J ∧
      ‖φ (Q484.Mixed.jetConvolution P (fun i => C (t (markAddEquiv b y) i)) j)‖ ≤ H * (p:ℝ)^J := by
  intro φ t
  exact constantJetReceive embed point a (t y) P (J:=J) (ε:=ε) (H:=H) (B:=(p:ℝ)^J)
    (pureColumn_norm e ιe w label y embed hp hpv)

end Q484.QuantTheta

