import Q484.HeightFull.OrbitShiftLambdaGlobal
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
theorem orbitShiftLambdaBlock
    {K : FinitePlace F → Type} [∀ v, NormedField (K v)] [∀ v, DecidableEq (K v)]
    (W : ∀ v, WeierstrassCurve.Affine (K v)) [∀ v, (W v).IsElliptic]
    (emb : ∀ v, B →+ (W v).Point)
    {M : I → Type} [∀ i, Fintype (M i)] (D : ∀ i, M i → B)
    (Z : FinitePlace F → Finset Rows) (s : Finset (FinitePlace F))
    (normN : ∀ v ∈ s, ‖(N : K v)‖ = v (N : F))
    (hz : ∀ v ∈ s, ∀ z ∈ Z v, z ∉ orbitShiftLocalBad e Q basis β p t (W v) (emb v) (MarkedProjection.orbitDeleted D))
    (a : InfinitePlace F → ℝ) (H : ℝ) (ha : ∀ v, a v ≤ H) :
    let R := orbitShiftActual e Q basis β p t
    let f := fun v (x : B) => Real.log (max 1 ‖affineCoords (W v) (emb v x) false‖) / 2
    let cost := fun v z => (∑ j, f v (R z j)) +
      (∑ i, ∑ k, (f v (R z (.inl i) - D i k) + f v (R z (.inl i) + D i k)))
    coefficientCost s (fun v => (insert 0 ((Z v).image (cost v))).max' (by simp)) a ≤
      ((Fintype.card J : ℝ) + 2 * ∑ i, (Fintype.card (M i) : ℝ)) * Real.log N + H := by
  intro R f cost
  unfold coefficientCost
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (orbitIntegerCost s N (NeZero.ne N)) (by positivity))
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · apply mul_nonneg (by positivity)
      apply neg_nonneg.mpr
      exact Real.log_nonpos (NonnegHomClass.apply_nonneg v _)
        ((show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
          (by simp) (map_one v))
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    have h := (orbitShiftLambdaSum e Q basis β p t (W v) (emb v) D z (hz v hv z hz')).2.2
    rw [normN v hv, Real.log_inv] at h
    exact h
  · refine (sum_le_sum (s := univ) fun v _ =>
      mul_le_mul_of_nonneg_left (ha v) (show 0 ≤ (v.mult : ℝ) / finrank ℚ F by positivity)).trans_eq ?_
    rw [← sum_mul, infinite_weight_normalized, one_mul]
end
#print axioms orbitShiftLambdaBlock
end Q484.Height


