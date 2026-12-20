import Q484.HeightFull.OrbitShiftLambdaSum
import Q484.Local.CoefficientHeight
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N) (b : killedBy N B ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
open NumberField Module Q484.Local
variable {F : Type} [Field F] [NumberField F]
theorem orbitIntegerCost (s : Finset (FinitePlace F)) (n : ℕ) (hn : n ≠ 0) :
    (∑ v ∈ s, -Real.log (v (n : F)) / finrank ℚ F) ≤ Real.log n := by
  classical
  have hnK : (n : F) ≠ 0 := by exact_mod_cast hn
  have vp (v : FinitePlace F) : 0 < v (n : F) :=
    lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _) (Ne.symm ((map_ne_zero v).mpr hnK))
  have nonneg (v : FinitePlace F) : 0 ≤ -Real.log (v (n : F)) := by
    apply neg_nonneg.mpr
    exact Real.log_nonpos (vp v).le
      ((show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
        (by simp) (map_one v))
  have hs : (Function.mulSupport (fun v : FinitePlace F => v (n : F))).Finite :=
    FinitePlace.hasFiniteMulSupport hnK
  let t := s ∪ hs.toFinset
  have ht : ∀ v : FinitePlace F, v ∉ t → v (n : F) = 1 := by
    intro v hv
    by_contra he
    exact hv (Finset.mem_union.mpr (Or.inr (hs.mem_toFinset.mpr he)))
  have cost := finite_integer_binary_cost (K := F) n hn t ht
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have heq : (∑ v ∈ t, -Real.log (v (n : F)) / finrank ℚ F) = Real.log n := by
    rw [← Finset.sum_div, ← Finset.sum_div, div_right_comm] at cost
    rw [← Finset.sum_div]
    exact (div_left_inj₀ h2).mp cost
  rw [← heq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left)
    (fun v _ _ => div_nonneg (nonneg v) (by positivity))
theorem orbitShiftLambdaGlobal
    {K : FinitePlace F → Type} [∀ v, NormedField (K v)] [∀ v, DecidableEq (K v)]
    (W : ∀ v, WeierstrassCurve.Affine (K v)) [∀ v, (W v).IsElliptic]
    (emb : ∀ v, B →+ (W v).Point)
    {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)
    (z : Rows) (s : Finset (FinitePlace F))
    (normN : ∀ v ∈ s, ‖(N : K v)‖ = v (N : F))
    (hz : ∀ v ∈ s, z ∉ orbitShiftLocalBad e Q basis β p t (W v) (emb v) (MarkedProjection.orbitDeleted D))
    (a : InfinitePlace F → ℝ) (H : ℝ) (ha : ∀ v, a v ≤ H) :
    let R := orbitShiftActual e Q basis β p t z
    let f := fun v (x : B) => Real.log (max 1 ‖affineCoords (W v) (emb v x) false‖) / 2
    coefficientCost s (fun v => (∑ j, f v (R j)) +
      (∑ i, ∑ k, (f v (R (.inl i) - D i k) + f v (R (.inl i) + D i k)))) a ≤
      ((Fintype.card J : ℝ) + 2 * ∑ i, (Fintype.card (M i) : ℝ)) * Real.log N + H := by
  intro R f
  unfold coefficientCost
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (orbitIntegerCost s N (NeZero.ne N)) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := (orbitShiftLambdaSum e Q basis β p t (W v) (emb v) D z (hz v hv)).2.2
    rw [normN v hv, Real.log_inv] at h
    exact h
  · refine (sum_le_sum (s := univ) fun v _ =>
      mul_le_mul_of_nonneg_left (ha v) (show 0 ≤ (v.mult : ℝ) / finrank ℚ F by positivity)).trans_eq ?_
    rw [← sum_mul, infinite_weight_normalized, one_mul]
end
#print axioms orbitShiftLambdaGlobal
end Q484.Height

