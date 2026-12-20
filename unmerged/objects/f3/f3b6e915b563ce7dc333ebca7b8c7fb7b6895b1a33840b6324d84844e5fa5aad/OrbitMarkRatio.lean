import Q484.HeightFull.OrbitMarkPoints
import Q484.HeightFull.MarkedCurveRatio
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
  {K : Type} [NormedField K]
open MarkedProjection Q484.HeightFull WeierstrassCurve.Affine
variable {M : I → Type} [∀ i, Fintype (M i)] (pts : ∀ i, M i → B)

theorem orbitMarkRatio [CharZero K] [IsUltrametricDist K]
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic] (φ : B →+ (markedShort g₂ g₃).Point)
    (z : Rows)
    (hz : z ∉ orbitShiftLocalBad e Q basis β p t (markedShort g₂ g₃) φ (orbitDeleted pts))
    (hn : ‖(N:K)‖ = 1) (a : Values (F:=K) M) (w : ∀ i, M i → K)
    (hg : ‖g₂‖ ≤ 1 ∧ ‖g₃‖ ≤ 1)
    (hu : ∀ i j, ‖a.U i j‖ ≤ 1 ∧ ‖(w i j)⁻¹‖ ≤ 1)
    (h : ∀ i, (markedShort g₂ g₃).Nonsingular (a.W i) (a.W' i/2))
    (k : ∀ i j, (markedShort g₂ g₃).Nonsingular (a.U i j) (w i j/2))
    (hr : ∀ i, Point.some _ _ (h i) = φ (orbitShiftActual e Q basis β p t z (.inl i)))
    (hk : ∀ i j, Point.some _ _ (k i j) = φ (pts i j))
    (hx : ∀ i j, a.W i ≠ a.U i j)
    (nt : ∀ i j, (2:ℕ) • φ (pts i j) ≠ 0)
    (hs : ‖a.X‖ ≤ 1) (hb : ∀ i, ‖a.B i‖ ≤ 1)
    (units : ∀ i j, ‖a.Y i j‖ ≤ 1 ∧ ‖(a.Y i j)⁻¹‖ ≤ 1) :
    ∀ j : Unit × P M, ‖point True a j.1 j.2 / point True a j.1 (denom M j.1)‖ ≤ 1 := by
  let v : AbsoluteValue K ℝ :=
    { toFun := norm
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun _ => norm_eq_zero
      add_le' := norm_add_le }
  have hi := orbitMarkInputs e Q basis β p t (markedShort g₂ g₃) φ pts z hz hn a
    (fun _ => g₂) (fun _ => g₃) w (fun _ => hg) hu
    (fun i => by rw [← hr]; rfl)
  have eq := MarkedCurveEquations.ofPoints a (fun _ => g₂) (fun _ => g₃) w h k hx
    (fun i j => by rw [hk]; exact nt i j)
  simp only [hr,hk] at eq
  have hc := eq.bound (by norm_num) v 0 le_rfl
    (fun x y => by rw [Real.exp_zero,one_mul]; exact IsUltrametricDist.norm_add_le_max x y)
    (fun x hx' => by rw [Real.exp_zero]; exact hi x hx')
  rw [mul_zero] at hc
  simpa only [Real.exp_zero] using markedCurveRatioPlace (ok:=True) a norm
    norm_zero norm_one 0 le_rfl (fun _ => by simpa using hs)
    (fun _ i => by simpa using hb i) (fun _ => hc)
    (fun _ i j => ⟨0,le_rfl,by simpa using units i j⟩)
#print axioms orbitMarkRatio
end
end Q484.Height
