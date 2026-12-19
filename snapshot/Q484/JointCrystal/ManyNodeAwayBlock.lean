import Q484.HeightFull.OrbitShiftAway
import Q484.JointCrystal.CurveBoxChartPoints
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.HeightFull Finset NumberField
open scoped Classical
set_option maxHeartbeats 2400000
variable {N : ℕ} [NeZero N] {B K : Type} [AddCommGroup B] [NormedField K]
  [CharZero K] [IsUltrametricDist K] [DecidableEq K]
theorem manyNodeAwayBlock
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (emb : B →+ W.Point) (inj : Function.Injective emb)
    (base : B) (pt : (Fin 2 → ZMod N) → B) (hi : Function.Injective pt)
    (ht : ∀ x, N • pt x = N • base) (D : Finset B)
    (X : B → ℝ) (C R : ℝ) (hC : 0 ≤ C) (hR : ‖(N:K)‖ = R)
    (hX : ∀ P ≠ 0, X P ≤ C * ‖affineCoords W (emb P) false‖) :
    ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ D.card ∧
      ∀ x ∉ bad, ∀ w ∈ D, pt x - w ≠ 0 ∧ X (pt x - w) ≤ C * R⁻¹ ^ 2 := by
  let H := (deepFormalSubgroup W h₁ h₂ h₃ ha hb N).comap emb
  have hN (z) (hz : z ∈ H) (he : N • z = 0) : z = 0 := by
    apply inj
    rw [map_zero]
    exact deepFormal_no_torsion W h₁ h₂ h₃ ha hb N _ hz (by rw [← map_nsmul,he,map_zero])
  obtain ⟨poles,hp,hcov⟩ := torsion_ball_poles H hN base D
  refine ⟨univ.filter (fun x => pt x ∈ poles),?_,?_⟩
  · exact (card_le_card_of_injOn pt (fun _ hx => (mem_filter.mp hx).2) hi.injOn).trans hp
  intro x hx w hw
  have hn : pt x - w ∉ H := fun h => hx (mem_filter.mpr ⟨mem_univ _,hcov _ (ht x) ⟨w,hw,h⟩⟩)
  have nz : pt x - w ≠ 0 := fun he => hn (he.symm ▸ H.zero_mem)
  obtain ⟨_,le⟩ := deepFormal_log W h₁ h₂ h₃ ha hb N (emb (pt x - w)) hn
  refine ⟨nz,(hX _ nz).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [hR] at le
  have pos : 0 < R := by rw [← hR]; exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))
  refine (le_max_right (1:ℝ) _).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Nat.cast_ofNat]
  exact le
#print axioms manyNodeAwayBlock
end Q484.JointCrystal
