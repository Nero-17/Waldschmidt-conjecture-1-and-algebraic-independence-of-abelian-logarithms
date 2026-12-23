import Q484.Spectral.Path
import Q484.Spectral.NetworkSaving
import JActualAppStationLength
import Q484Recovery059

namespace Q484.Spectral
open Real
set_option maxHeartbeats 2000000

private theorem u29HorizontalWire (p q : ℝ × ℝ) (hp : p.1 ≤ q.1) :
    cartesianLength (p.1,0) (q.1,0) = q.1 - p.1 ∧
    cartesianLength (p.1,0) (q.1,0) ≤ cartesianLength p q := by
  simp only [cartesianLength,sub_self,zero_pow (by decide : 2 ≠ 0),add_zero]
  constructor
  · rw [Real.sqrt_sq_eq_abs,abs_of_nonpos (sub_nonpos.mpr hp),neg_sub]
  · exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private theorem u29VerticalWire (p : ℝ × ℝ) :
    cartesianLength (p.1,0) p = |p.2| ∧ cartesianLength p (p.1,0) = |p.2| := by
  simp [cartesianLength,Real.sqrt_sq_eq_abs]

theorem u29ActualEdgePrice {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsize : (s : ℝ) ≤ U) (c h : ℝ) :
    let x := stationAbscissa s U
    let η := (U^20)⁻¹
    let γ := (sqrt (1 + 4*η^2) - 1)/2
    let p := fun i => chainPosition s U (stationIndex29 s i)
    let q := fun i => ((p i).1,(0 : ℝ))
    let u := fun i => cartesianLength (q i) (q (i+1))
    let ℓ := fun i => cartesianLength (p i) (p (i+1))
    let main := fun i => u i*c + ℓ i*h
    let cost := edgeExpense s x U c h
    p 0 = (0,0) ∧ p s = (1/2,η) ∧ p (s+1) = (1,0) ∧
    u s = 1/2 ∧ ℓ s = 1/2 * sqrt (1 + 4*η^2) ∧
    (∀ i ≤ s, u i = stationProjection x s i ∧ ℓ i = stationLength x η s i ∧
      cartesianLength (q i) (p i) ≤ η ∧ cartesianLength (p (i+1)) (q (i+1)) ≤ η ∧
      u i ≤ ℓ i ∧ cost i = main i + ℓ i*(U^100)⁻¹) ∧
    (∑ i ∈ Finset.range (s+1), u i) = 1 ∧
    (∑ i ∈ Finset.range (s+1), ℓ i) = 1 + 2*γ ∧
    (∑ i ∈ Finset.range (s+1), main i) = c+h+2*γ*h ∧
    (∑ i : Fin (s+1), cost i.val) = c+h+2*γ*h+(1+2*γ)*(U^100)⁻¹ ∧
    (∑ i ∈ Finset.range s, cost i) + main s =
      c+h+2*γ*h+(1+2*γ)*(U^100)⁻¹-ℓ s*(U^100)⁻¹ := by
  intro x η γ p q u ℓ main cost
  obtain ⟨h0,hend,_,_,mono⟩ := stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsize
  obtain ⟨height,_,total,_⟩ := stationActual059 hs hu hsize
  have line (i : ℕ) (hi : i ≤ s) : p i = (x i, 2*η*x i) := by
    cases i with
    | zero => simp [p,stationIndex29,chainPosition,x,h0]
    | succ i =>
      unfold p
      rw [stationIndex29,dif_pos (show i < s by omega)]
      rfl
  have finish : p (s+1) = (1,0) := by simp [p,stationIndex29,chainPosition]
  have start : p 0 = (0,0) := by rw [line 0 (Nat.zero_le _),show x 0 = 0 from h0]; simp
  have apex : p s = (1/2,η) := by
    rw [line s le_rfl,show x s = 1/2 from hend]
    congr 1
    ring
  have horiz (i : ℕ) (hi : i ≤ s) :
      u i = stationProjection x s i ∧ u i ≤ ℓ i := by
    have step : (p i).1 ≤ (p (i+1)).1 ∧
        (p (i+1)).1 - (p i).1 = stationProjection x s i := by
      rcases hi.eq_or_lt with he | lt
      · subst i
        rw [apex,finish,stationProjection,ite_eq_left rfl,show x s = 1/2 from hend]
        norm_num
      · rw [line i lt.le,line (i+1) lt,stationProjection,ite_eq_right lt.ne]
        exact ⟨mono i lt,rfl⟩
    have wire := u29HorizontalWire (p i) (p (i+1)) step.1
    exact ⟨wire.1.trans step.2,wire.2⟩
  have len (i : ℕ) (hi : i ≤ s) : ℓ i = stationLength x η s i :=
    stationIndexLength29 hs hu hsize i (Nat.lt_succ_of_le hi)
  have price (i : ℕ) (hi : i ≤ s) : cost i = main i + ℓ i*(U^100)⁻¹ := by
    unfold main
    rw [(horiz i hi).1,len i hi] <;> rfl
  have usum : (∑ i ∈ Finset.range (s+1), u i) = 1 := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (stationProjectionSum x s h0)
    intro i hi
    exact (horiz i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  have lsum : (∑ i ∈ Finset.range (s+1), ℓ i) = 1+2*γ := total
  have base : (∑ i ∈ Finset.range (s+1), main i) = c+h+2*γ*h := by
    unfold main
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,usum,lsum]
    ring
  have charged : (∑ i ∈ Finset.range (s+1), cost i) =
      c+h+2*γ*h+(1+2*γ)*(U^100)⁻¹ := by
    have e : (∑ i ∈ Finset.range (s+1), cost i) =
        ∑ i ∈ Finset.range (s+1), (main i + ℓ i*(U^100)⁻¹) :=
      Finset.sum_congr rfl fun i hi => price i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    rw [e,Finset.sum_add_distrib,← Finset.sum_mul,base,lsum]
  refine ⟨start,apex,finish,?_,(len s le_rfl).trans (stationLengthLast η hend),
    ?_,usum,lsum,base,?_,?_⟩
  · rw [(horiz s le_rfl).1,stationProjection,ite_eq_left rfl,show x s = 1/2 from hend]
    norm_num
  · intro i hi
    exact ⟨(horiz i hi).1,len i hi,
      (u29VerticalWire (p i)).1.le.trans (height i (by omega)),
      (u29VerticalWire (p (i+1))).2.le.trans (height (i+1) (by omega)),
      (horiz i hi).2,price i hi⟩
  · rw [Fin.sum_univ_eq_sum_range]
    exact charged
  · rw [Finset.sum_range_succ,price s le_rfl,← add_assoc] at charged
    exact eq_sub_of_add_eq charged

#print axioms u29ActualEdgePrice
end Q484.Spectral
