import Q484.HeightFull.OrbitShiftLocalLoci
import Q484.HeightFull.HpSlopeWindow
import Q484.HeightFull.MarkedUnitPairClear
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
  (row : ∀ z, (basis z).1 = coordinateKilledBy N I b (torsionProjection N p z))

open MarkedUnit
variable {K : Type} [NormedField K] [DecidableEq K] [CharZero K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (emb : B →+ W.Point)
  {T : I → Type} [∀ i, Fintype (T i)] (q : ∀ i, T i → B) (aux : ∀ i, T i → Fin 3 → B)

theorem orbitShiftWindowNorm (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (hpSlopeWindow q aux))
    (X : B → ℝ) (C R : ℝ) (hC : 0 ≤ C) (hR : ‖(N:K)‖ = R)
    (hX : ∀ P ≠ 0, X P ≤ C * ‖affineCoords W (emb P) false‖) :
    (∀ j, let P := orbitShiftActual e Q basis β p t z j
          P ≠ 0 ∧ X P ≤ C * R⁻¹ ^ 2) ∧
    ∀ i k, ∀ w ∈ slopeWindow (q i k) (aux i k),
      let P := p (orbitMarkedPoint Q basis (z ∘ e.symm)) i + w
      P ≠ 0 ∧ X P ≤ C * R⁻¹ ^ 2 := by
  have good (j : J) (r : B) (hr : r ∈ hpSlopeWindow q aux j) :
      let P := orbitShiftActual e Q basis β p t z j - r
      P ≠ 0 ∧ X P ≤ C * R⁻¹ ^ 2 := by
    intro P
    obtain ⟨hne,_,bound⟩ := orbitShiftLocalLambda e Q basis β p t W emb (hpSlopeWindow q aux) z hz j r hr
    have nz : P ≠ 0 := sub_ne_zero.mpr hne
    refine ⟨nz,(hX P nz).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    rw [hR] at bound
    have pos : 0 < R := by rw [← hR]; exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
    refine (le_max_right (1:ℝ) _).trans ?_
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    rw [Nat.cast_ofNat]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp bound |>.trans_eq (mul_comm _ _)
  constructor
  · intro j
    simpa only [sub_zero] using good j 0 (hpSlopeWindowZero q aux j)
  · intro i k w hw
    simpa only [sub_neg_eq_add,orbitShiftActual] using good (.inl i) (-w)
      (hpSlopeWindowSub q aux i k (slopeWindow_neg _ _ _ hw))

end
#print axioms orbitShiftWindowNorm
end Q484.Height


