import JMapBridgeRecovery134ChartBasisRows
import JMapBridgeN15LiftedSubfamilyMark

namespace Q484.N15
open Q484.Quant MvPolynomial
set_option maxHeartbeats 2200000

/-- Positive integral scaling, with the original degree and exponent. -/
theorem n15IntegralMeasureNatMul {ι M : Type} [NormedField M]
    {z : ι → M} {r c : ℕ} {E : ℝ} (hc : 0 < c) (hE : 0 < E)
    (h : IntegralMeasure z r E) : IntegralMeasure (fun i => (c : M) * z i) r E := by
  classical
  obtain ⟨A,hA,h⟩ := h
  have hc₁ : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hcr : 1 ≤ (c:ℝ)^r := one_le_pow₀ hc₁
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := 1 + Real.log ((c:ℝ)^r) / Real.log 2
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (Real.log_nonneg hcr) h₂.le)
  refine ⟨A * B^E, by positivity, ?_⟩
  intro q hq hd H hH hcoeff
  let a := fun e : ι →₀ ℕ => q.coeff e * (c : ℤ)^(∑ i ∈ e.support, e i)
  let P : MvPolynomial ι ℤ := ∑ e ∈ q.support, monomial e (a e)
  have hP (e : ι →₀ ℕ) : P.coeff e = a e := by
    by_cases he : e ∈ q.support
    · simp [P,coeff_monomial,he]
    · have hz := not_ne_iff.mp (mt mem_support_iff.mpr he)
      simp [P,coeff_monomial,he,a,hz]
  have hp : P ≠ 0 := by
    intro hz
    apply hq
    ext e
    have he := hP e
    rw [hz,MvPolynomial.coeff_zero] at he
    rw [MvPolynomial.coeff_zero]
    exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ (by exact_mod_cast hc.ne'))
  have hdeg : P.totalDegree ≤ r := by
    refine Finset.sup_le fun e he => (le_totalDegree (p := q) ?_).trans hd
    apply mem_support_iff.mpr
    intro hz
    exact mem_support_iff.mp he (by rw [hP]; simp [a,hz])
  have hval : eval z (MvPolynomial.map (algebraMap ℤ M) P) =
      eval (fun i => (c:M)*z i) (MvPolynomial.map (algebraMap ℤ M) q) := by
    conv_rhs => rw [MvPolynomial.as_sum q]
    simp only [P,map_sum,MvPolynomial.map_monomial,eval_monomial]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [a,map_mul,map_pow,map_natCast,Finsupp.prod,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  have hH' : 0 < H := by linarith
  obtain ⟨hpos,hbound⟩ := h P hp hdeg (H*(c:ℝ)^r)
    (hH.trans (le_mul_of_one_le_right hH'.le hcr)) (by
      intro e
      by_cases he : e ∈ q.support
      · have de : (∑ i ∈ e.support, e i) ≤ r := (le_totalDegree he).trans hd
        rw [hP]
        simp only [a,Int.cast_mul,Int.cast_pow,Int.cast_natCast,abs_mul,abs_pow,Nat.abs_cast]
        exact mul_le_mul (hcoeff e) (pow_le_pow_right₀ hc₁ de) (by positivity) hH'.le
      · have hz := not_ne_iff.mp (mt mem_support_iff.mpr he)
        rw [hP]
        simp only [a,hz,zero_mul,Int.cast_zero,abs_zero]
        positivity)
  rw [hval] at hpos hbound
  refine ⟨hpos,hbound.trans ?_⟩
  have hlog : Real.log (H*(c:ℝ)^r) ≤ B * Real.log H := by
    rw [Real.log_mul hH'.ne' (by positivity)]
    unfold B
    rw [add_mul,one_mul]
    apply add_le_add le_rfl
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ h₂).mpr (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) hH) (Real.log_nonneg hcr))
  rw [mul_assoc,← Real.mul_rpow hB.le (Real.log_nonneg (by linarith : 1 ≤ H))]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hcr)) hlog hE.le) hA.le)

theorem n15ExactMarked {ι M : Type} [Fintype ι] [NormedField M] [CharZero M] [IsUltrametricDist M]
    {z : ι → M} {r c : ℕ} {D : ℝ} (hc : 0 < c) (hD : 0 < D)
    (exactRow : ExactHeightMeasure z (1*r) D) :
    IntegralMeasure (fun i => (c : M) * z i) r D := by
  rw [one_mul] at exactRow
  exact n15IntegralMeasureNatMul hc hD ((exactHeightMeasure_iff_integral hD.le).mp exactRow)

#print axioms n15IntegralMeasureNatMul
#print axioms n15ExactMarked
end Q484.N15

open Module
open Q484.Signed Q484.OneEquation NumberField IsDedekindDomain
open Q484.QuantTheta
open NormedSpace
open Q484.Projection.ProjectiveChart
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.ReceivingFull Q484.ChartPhysical Q484.Stopping Q484.FourierCut
open Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth MvPolynomial
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open Q484.Mixed Q484.General

open Q484.Projection Q484.AddChange Filter Topology
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

open scoped TensorProduct
open Q484.Perimeter Q484.Spectral

set_option maxHeartbeats 24000000
set_option maxRecDepth 24000
open Q484.Quant

open Q484.N15

/- Q484Recovery135: after the adapted lift in Recovery134 and before the
quotient restriction, call n15ChartMarkedSubfamily on the same log and x.
Supply places and fields from all_places_measure_bases and ninth16FullMixed
at the actual chart basis, units from sixth14UnitCoordinates, quotient and
C,hc,log,hlog from the adapted chart and normalized log. Replace j,hq
with the original quotient injection and coordinate identity. Apply the
result at the disk multiplier c from the same row, using hm for the actual
marked vector. Restore hu, hd, density, independence and the common field
data from the original chain and recheck this call. No full marked measure
or independently selected basis is required. -/
theorem n15ChartMarkedSubfamily
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z}) (A : AbelianVariety K)
    (E : VectorExtension A) (hu : E.universal)
    {g : ℕ} (quotient : Basis (Fin g) K (lieSpace A.variety A.origin))
    (places : ∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
      ∃ log : E.points →+ (Fin (2*g) → L),
        (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
          (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
          E.normalizedLog p C log) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
          measuredCoordinates (K:=K) (2*g) (log x) ∧
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
          measuredCoordinates (K:=K) (2*g + Fintype.card T)
            (Sum.elim (log x) (fun i => (f (a i)).toAdd)))
    (fields : ∀ b : Basis (Fin (2*g)) K (lieSpace E.total E.origin),
      ∃ log : E.points →+ (Fin (2*g) → L),
        (∀ C : E.parameters (Fin (2*g)), E.goodParameters C →
          (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) →
          E.normalizedLog p C log) ∧
        ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
        ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ a : T → Kˣ, independentModP u a →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        0 < 2*g + Fintype.card T →
        ∀ d r : ℕ, 1 ≤ d → 2 ≤ r → ∀ D : ℝ, criticalExponent (2*g + Fintype.card T) (d*r) < D →
        let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
        UniformFieldMeasure z r d D)
    (units : ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
        ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
        ∀ a : T → Kˣ, independentModP u a →
          ∃ y : T → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) ∧
            (∀ i, f (y i) = f (a i)) ∧ independentModP u y) :
    ∀ n : ℕ, n = 2*g → ∀ C : E.parameters (Fin n), E.goodParameters C →
    ∀ log : E.points →+ (Fin n → L), E.normalizedLog p C log →
    ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
    ∀ (T : Type) [Fintype T] (u : Kˣ), (u : K) = p →
    ∀ a : T → Kˣ, independentModP u a →
    ∀ f : Kˣ →* Multiplicative L, NormalizedLog p (algebraMap K L) f →
    0 < n + Fintype.card T →
    let z := Sum.elim (log x) (fun i => (f (a i)).toAdd)
    ∀ (r : ℕ), 2 ≤ r → ∀ D : ℝ, criticalExponent (n + Fintype.card T) r < D →
    ∀ (c : ℕ), 0 < c → ∀ (j : Fin g ↪ Fin n) (zq : Fin g ⊕ T → L)
      (marked : Fin n ⊕ T → L), zq = z ∘ Sum.map j id →
      marked = (fun i => (c : L) * z i) →
      IntegralMeasure marked r D ∧
    Fintype.card (Fin n ⊕ T) = Fintype.card (Q484.Measure.N15Index g (Fintype.card T)) ∧
    ∃ A : ℝ, 0 < A ∧ ∀ (α : Type) (e : α ↪ (Fin g ⊕ T)),
      ∀ f : MvPolynomial α ℤ, f ≠ 0 → f.totalDegree ≤ r →
      let p := clearMarked c r (MvPolynomial.rename (Sum.map j (id : T → T) ∘ e) f)
      MvPolynomial.rename (Sum.map j (id : T → T)) (MvPolynomial.rename e (clearMarked c r f)) = p ∧
      MvPolynomial.rename (Sum.map j (id : T → T)) (clearMarked c r (MvPolynomial.rename e f)) = p ∧
      p ≠ 0 ∧ p.totalDegree = f.totalDegree ∧
      MvPolynomial.eval marked (MvPolynomial.map (algebraMap ℤ L) p) =
        (c : L)^r * MvPolynomial.eval (zq ∘ e) (MvPolynomial.map (algebraMap ℤ L) f) ∧
      ∀ H : ℝ, 2 ≤ H → (∀ m, |(f.coeff m : ℝ)| ≤ H) →
        0 < ‖MvPolynomial.eval (zq ∘ e) (MvPolynomial.map (algebraMap ℤ L) f)‖ ∧
        -Real.log ‖MvPolynomial.eval (zq ∘ e) (MvPolynomial.map (algebraMap ℤ L) f)‖ ≤
          (2 : ℝ) ^ (A * Real.log H ^ D) := by
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  intro n hn C hc log hlog x hx T ft u hu' a ha f hf hlen z r hr D hD c hpos j zq marked hq hm
  obtain ⟨_,_,rows⟩ := recovery134ChartBasisRows K p L hd A E hu quotient places fields units
    n hn C hc log hlog
  obtain ⟨_,_,_,_,_,measures⟩ := rows x hx T u hu' a ha f hf hlen
  have threshold : criticalExponent (n + Fintype.card T) (1*r) < D := by
    rw [one_mul]
    exact hD
  have positive : 0 < D := lt_of_le_of_lt (by unfold criticalExponent; positivity) hD
  have base : ExactHeightMeasure z (1*r) D := (measures 1 r le_rfl hr D threshold).1
  have full : IntegralMeasure marked r D := by
    rw [hm]
    exact n15ExactMarked hpos positive base
  exact ⟨full,n15LiftedSubfamilyMark j hn hr hpos positive z zq marked hq hm full⟩

#print axioms n15ChartMarkedSubfamily
end Q484.ReceivingFull
