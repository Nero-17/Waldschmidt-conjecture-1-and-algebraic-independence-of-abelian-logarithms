import Q484.JointCrystal.Entry75QuadGauge
import Q484.JointCrystal.Entry75PullGraph
import Q484.JointCrystal.Entry75QuadPoints
import Q484.JointCrystal.Entry75GraphCompose
import Q484.JointCrystal.Entry75ShiftRealize
import Q484.JointCrystal.Entry75MatrixCompose
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull WeierstrassCurve.Affine
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k] [IsAlgClosed k]
set_option maxHeartbeats 2800000

theorem entry75QuadLift (E : WeierstrassCurve k) [E.IsElliptic]
    (a : AddMonoid.End E.toAffine.Point) (ns : ∀ n : ℤ, ∃ x, a x ≠ n • x)
    {A : Matrix (Fin 2) (Fin 2) k} (lift : LiftShortAction E a A)
    (t : ℤ) (d : ℕ) (quad : ∀ P, a (a P) - t • a P + d • P = 0) :
    A^2 - (t:k) • A + (d:k) • (1:Matrix (Fin 2) (Fin 2) k) = 0 := by
  obtain ⟨inst, B, u, G, hu, act, rfl⟩ := lift
  letI := inst
  letI : Infinite E.toAffine.Point := infinite_affine_points E.toAffine
  obtain ⟨C, v, hv, dv⟩ := entry75PullGraph E a ns B u hu (t-1)
  obtain ⟨D, w, hw, dw⟩ := entry75PullGraph E a ns B u hu (d:ℤ)
  have eq := entry75GraphCompose B C D a _ _ u v w hu hv hw (entry75QuadPoints a t d quad)
  obtain ⟨av, mv⟩ := entry75ShiftRealize E u v G (t-1) act dv
  obtain ⟨aw, mw⟩ := entry75ShiftRealize E u w G (d:ℤ) act dw
  have comp := transportCohomRealizes.comp act av
  rw [eq] at comp
  have hh := entry75MatrixUnique E comp aw
  rw [transport_matrix_comp, mv, mw] at hh
  exact entry75QuadGauge _ t d (E.b₂/12) hh

#print axioms entry75QuadLift
end Q484.JointCrystal
