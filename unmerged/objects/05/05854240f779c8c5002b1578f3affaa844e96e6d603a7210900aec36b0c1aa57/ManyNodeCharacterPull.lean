import Q484.JointCrystal.ManyNodeFinalJet
import Q484.Readout.CharacterJet
namespace Q484.JointCrystal
open Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
variable {d : ℕ}

def manyNodeCharacterMatrix (H : Fin d → Option (Fin 2) → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (δ : Fin d → ℂ) (ix : Fin d → Fin d) (emb : Fin d → Option (Fin 2) → Fin 2 → Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun j l => characterDirection (H l) (δ l) (ix l) (emb l) (Pi.single j 1)

theorem manyNodeCharacterPull (T : Matrix (Fin d) (Fin d) ℂ)
    (H : Fin d → Option (Fin 2) → (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    (δ : Fin d → ℂ) (ix : Fin d → Fin d) (emb : Fin d → Option (Fin 2) → Fin 2 → Fin d)
    (u : Fin d → ℤ) (l j : Fin d) :
    manyNodeAxisFlow (T.transpose * manyNodeCharacterMatrix H δ ix emb) u l j =
      (u l : ℂ) * characterDirection (H l) (δ l) (ix l) (emb l) (fun k => T k j) := by
  let f := characterDirection (H l) (δ l) (ix l) (emb l)
  have h : (fun k => T k j) = ∑ k, T k j • (Pi.single k 1 : Fin d → ℂ) := by
    funext a
    simp [Finset.sum_apply,Pi.single_apply]
  simp only [manyNodeAxisFlow,Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true,Matrix.mul_apply,Matrix.transpose_apply,
    manyNodeCharacterMatrix,Matrix.of_apply]
  rw [mul_comm _ (u l : ℂ),h,map_sum]
  simp only [map_smul,smul_eq_mul]

#print axioms manyNodeCharacterPull
end
end Q484.JointCrystal
