import Q484.JointCrystal.Entry75Window
import Q484.JointCrystal.Entry75Action
import Q484.JointCrystal.Entry75Field
import Q484.JointCrystal.Entry75Disc
import Q484.JointCrystal.Entry75Ideal

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {M N : Type} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {r : Basis (Fin 2) K M} {s : Basis (Fin 2) K N} {e : M ≃ₗ[K] N}
  {f : M →ₗ[K] M} {v : N →ₗ[K] N} {A : Matrix (Fin 2) (Fin 2) F}
local notation "J" => PairIndex I
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

theorem entry75Conclusion [IsAlgClosed K] {R : Type*} [DivisionRing R] [CharZero R]
    (action : CurveAction r s e f v A)
    (x : R) (t : ℤ) (d : ℕ) (quad : x^2 - (t:R)*x + (d:R) = 0)
    (ns : ∀ q : ℚ, x ≠ ↑q) (ht : A.trace = (t:F)) (hdeg : A.det = (d:F))
    (P : (Matrix (Fin 2) (Fin 2) F)ˣ) (Y : Matrix (Fin 2) (Fin 2) K)
    (basis : (algebraMap F K).mapMatrix P.val * Y = T * (algebraMap F K).mapMatrix P.val)
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    entry75IdealStatement F Y (t:F) (d:F) (originalMarks l g) := by
  obtain ⟨inter, hl, tr, det⟩ := action.spec
  have gen := entry75Window a ha l g A L T hl inter
    (entry75Disc (K:=K) x t d quad ns A ht hdeg) e₀ U D m hu hd data
  obtain ⟨yt, yd, orbit, marks⟩ := entry75Field P T Y basis (originalMarks l g) gen
  exact entry75Ideal orbit (t:F) (d:F) (by rw [yt, tr, ht]) (by rw [yd, det, hdeg])
    (originalMarks l g) marks

#print axioms entry75Conclusion
end Q484.JointCrystal
