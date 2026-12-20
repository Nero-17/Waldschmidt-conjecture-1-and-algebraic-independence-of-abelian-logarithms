import Q484.JointCrystal.Entry75Count
import Q484.JointCrystal.Entry75Window
import Q484.JointCrystal.Entry75Field
import Q484.JointCrystal.Entry75Ideal

namespace Q484.JointCrystal
open Module Q484.Crystal Q484.Height Q484.Criterion Q484.Readout
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {r : Basis (Fin 2) K V} {s : Basis (Fin 2) K W} {e : V ≃ₗ[K] W}
  {f : V →ₗ[K] V} {v : W →ₗ[K] W} {A : Matrix (Fin 2) (Fin 2) F} {p : ℕ}
local notation "J" => PairIndex I
local notation "T" => LinearMap.toMatrix s s v
local notation "L" => LinearMap.toMatrix r s e.toLinearMap

theorem entry75Prime [IsAlgClosed K] (h : CurveFrobenius r s e f v A p) (hp : p.Prime)
    {P R : Type} [AddCommGroup P] (φ : P →+ P) (i : R → P) (hi : Function.Injective i)
    (fixed : ∀ x, φ x = x ↔ x ∈ Set.range i)
    (deg : (1-A).det = (Nat.card (AddMonoidHom.id P - φ).ker : F))
    (a : ℤ) (ha : a ≠ 0) (l : I → Fin 2 → K) (g : J → K)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m))
    (B : (Matrix (Fin 2) (Fin 2) F)ˣ) (Y : Matrix (Fin 2) (Fin 2) K)
    (changeBasis : (algebraMap F K).mapMatrix B.val * Y = T * (algebraMap F K).mapMatrix B.val) :
    entry75IdealStatement F Y (((p : ℤ) + 1 - Nat.card R : ℤ) : F) (p : F)
      (originalMarks l g) := by
  obtain ⟨comm, cols, d, disc⟩ := h.spec hp
  have eq : v.comp e.toLinearMap = e.toLinearMap.comp f := LinearMap.ext comm
  have inter : T * L = L * A.map (algebraMap F K) := by
    rw [← cols, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, eq]
  have win := entry75Window a ha l g A L T d inter disc e₀ U D m hu hd data
  obtain ⟨tr, dt, gen, marks⟩ := entry75Field B T Y changeBasis (originalMarks l g) win
  apply entry75Ideal gen _ _ _ _ _ marks
  · have unit : IsUnit (L).det := by rw [d]; exact isUnit_one
    have conj := congrArg (fun X => X * L⁻¹) inter
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unit, Matrix.mul_one] at conj
    rw [tr, conj, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit,
      Matrix.mul_one, ← h.pointCount φ i hi fixed deg, ← h.trace_eq]
    simp [Matrix.trace_fin_two]
  · have det := congrArg Matrix.det inter
    simp only [Matrix.det_mul, d, one_mul, mul_one] at det
    rw [dt, det, ← h.det_eq]
    simp [Matrix.det_fin_two]

#print axioms entry75Prime
end Q484.JointCrystal
