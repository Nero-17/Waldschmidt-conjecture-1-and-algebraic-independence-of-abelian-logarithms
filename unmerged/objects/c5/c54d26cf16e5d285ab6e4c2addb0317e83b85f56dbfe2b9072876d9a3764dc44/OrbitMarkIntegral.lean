import Q484.HeightFull.OrbitMarkFamily
namespace Q484.Height
open Q484.Crystal Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
variable {B E U : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup U]
  (Q : E) (basis : killedBy N E ≃+ TorsionCoords I N)
  (β : killedBy N U ≃+ ZMod N × ZMod N)
  (p : E →+ (I → B)) (t : U →+ B)
  {K : Type} [NormedField K] [DecidableEq K]
  (W : WeierstrassCurve.Affine K) [W.IsElliptic] (emb : B →+ W.Point)
open MarkedProjection
variable {M : I → Type} [∀ i, Fintype (M i)] (pts : ∀ i, M i → B)

theorem orbitMarkFamily_integral (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t W emb (orbitDeleted pts))
    (hn : ‖(N:K)‖ = 1) (a : OrbitMarkIndex M) :
    let R := orbitMarkFamily pts (orbitShiftActual e Q basis β p t z) a
    emb R ≠ 0 ∧ ‖affineCoords W (emb R) false‖ ≤ 1 := by
  intro R
  obtain ⟨_,he,h⟩ := orbitMarkFamily_local e Q basis β p t W emb pts z hz a
  rw [hn,inv_one,Real.log_one] at h
  refine ⟨he,le_of_not_gt fun hbig => ?_⟩
  exact (not_lt_of_ge h) (half_pos (Real.log_pos (hbig.trans_le (le_max_right _ _))))

theorem torsion_short_integral [CharZero K] [IsUltrametricDist K]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ha : ‖W.a₄‖ ≤ 1) (hb : ‖W.a₆‖ ≤ 1)
    (P : W.Point) (hp : P ≠ 0) (ht : N • P = 0) (hn : ‖(N:K)‖ = 1) :
    ‖affineCoords W P false‖ ≤ 1 := by
  simpa only [hn,one_pow,div_one] using trace_slope_ball_point W h₁ h₂ h₃ ha hb P hp N ht
    (by exact_mod_cast NeZero.ne N) hn.le
end
#print axioms orbitMarkFamily_integral
#print axioms torsion_short_integral
end Q484.Height
