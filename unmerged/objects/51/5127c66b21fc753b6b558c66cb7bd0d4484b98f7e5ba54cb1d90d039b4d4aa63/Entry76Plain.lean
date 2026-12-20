import Q484.JointCrystal.Entry75Plain
import Q484.JointCrystal.Entry75KatzTranspose

namespace Q484.Katz
open Q484.Crystal Q484.JointCrystal MvPolynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
    {M : Matrix (Fin 2) (Fin 2) K} {t d : F}

theorem entry76_plain (h : entry75PlainStatement F M t d) :
    KatzOrbit F M ∧ M.trace = algebraMap F K t ∧ M.det = algebraMap F K d := by
  let ev (A : Matrix (Fin 2) (Fin 2) K) :=
    (aeval (fun ij : Fin 2 × Fin 2 => A ij.1 ij.2) :
      MvPolynomial (Fin 2 × Fin 2) F →ₐ[F] K).toRingHom
  have eq (A : Matrix (Fin 2) (Fin 2) K) :
      RingHom.ker (ev M) ≤ RingHom.ker (ev A) ↔
        A.trace = algebraMap F K t ∧ A.det = algebraMap F K d := by
    unfold entry75PlainStatement at h
    unfold ev
    rw [h, Ideal.span_le]
    simp [Set.insert_subset_iff, RingHom.mem_ker, Matrix.trace_fin_two,
      Matrix.det_fin_two, sub_eq_zero, and_comm]
  obtain ⟨ht,hd⟩ := (eq M).mp le_rfl
  refine ⟨?_,ht,hd⟩
  intro p hp T tr det
  exact (eq T).mpr ⟨tr.symm.trans ht,det.symm.trans hd⟩
    (show p ∈ RingHom.ker (ev M) from hp)

theorem entry76_plain_transpose (h : entry75PlainStatement F M.transpose t d) :
    KatzOrbit F M ∧ M.trace = algebraMap F K t ∧ M.det = algebraMap F K d := by
  obtain ⟨orb,ht,hd⟩ := entry76_plain h
  simpa only [Matrix.transpose_transpose, Matrix.trace_transpose, Matrix.det_transpose]
    using And.intro (entry75KatzTranspose orb) (And.intro ht hd)

#print axioms entry76_plain
#print axioms entry76_plain_transpose
end Q484.Katz
