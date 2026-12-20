import Q484.Katz.Entry77Pure
import Q484.Katz.OrdinarySep
import Q484.JointCrystal.Entry75Plain
import Q484.Crystal.Orbit

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal MvPolynomial

variable {L K : Type} [Field L] [CharZero L] [NormedField K] [CharZero K]
  [DecidableEq L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ L]
  [Algebra L K] [IsScalarTower ℚ L K] [IsUltrametricDist K] [IsAlgClosed K]
  {prime : ℕ} [Fact prime.Prime] {B T : Matrix (Fin 2) (Fin 2) K}

theorem Entry77Pure.plain (h : Entry77Pure L prime B) (A : Matrix (Fin 2) (Fin 2) L)
    (conj : T.transpose = B⁻¹ * A.map (algebraMap L K) * B)
    (hd : ‖T.det‖ < 1) (ht : ‖T.trace‖ = 1) :
    entry75PlainStatement L T.transpose A.trace A.det := by
  obtain ⟨hb,ideal⟩ := Entry77Pure.ideal L prime h
  have hu : IsUnit B.det := by rw [hb]; exact isUnit_one
  have tr : T.transpose.trace = (A.map (algebraMap L K)).trace := by
    rw [conj, Matrix.trace_mul_comm _ B, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B hu,
      Matrix.one_mul]
  have det : T.transpose.det = (A.map (algebraMap L K)).det := by
    rw [conj, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hb, Ring.inverse_one,
      one_mul, mul_one]
  have sep := matrix_ordinary_sep hd ht
  have gen : KatzOrbit L T.transpose := by
    refine orbit_of_double_frame A (Empty.elim : Empty → K) B T.transpose hb conj ?_ ?_
    · rw [← tr, ← det, Matrix.trace_transpose, Matrix.det_transpose]
      exact sep
    intro p hp n z
    let r : Empty ⊕ (Fin 2 × Fin 2) → Fin 2 × Fin 2 := Sum.elim Empty.elim id
    have eval (m : Empty → K) (C : Matrix (Fin 2) (Fin 2) K) :
        aeval (fun ij => C ij.1 ij.2) (rename r p) = aeval (markedEntries m C) p := by
      rw [aeval_rename]
      congr 2
      funext i
      cases i with
      | inl j => exact j.elim
      | inr _ => rfl
    rw [← eval] at hp ⊢
    obtain ⟨q,hq⟩ := (ideal _).mp hp
    rw [hq,map_mul]
    have hz := fiveShears_det z
    rw [Matrix.det_fin_two] at hz
    simp only [map_sub,map_mul,map_one,aeval_X,hz,sub_self,zero_mul]
  apply entry75PlainFromTraceDet
  apply trace_det_ideal gen
  · rw [tr]; simp [Matrix.trace_fin_two]
  · rw [det]; simp [Matrix.det_fin_two]

#print axioms Entry77Pure.plain
end Q484.Katz
