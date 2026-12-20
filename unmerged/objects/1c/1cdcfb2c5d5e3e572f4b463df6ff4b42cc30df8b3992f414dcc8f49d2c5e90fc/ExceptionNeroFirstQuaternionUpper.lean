import Q484.Crystal.ExceptionNeroFirstManyUpper
import Q484.Crystal.ExceptionNeroFirstManyPhysical
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 1800000

theorem firstQuaternionUpper (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    {F K α D : Type} [Field F] [Field K] [CharZero K] [Algebra k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] (N : α → D → Frame K) (t : Finset α)
    (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (det : ∀ i, (U i).det = 1) (inter : ∀ i x, U i * N i x = ρ x * U i)
    (w : F) (hw : w^2 = -3) (σ : F →+* K)
    (diag : ρ (2*ζ+1) = !![σ w,0;0,-σ w])
    (basis : ∀ x : D, ∃ p q r s : ℚ, x = p • (1:D) + q • (2*ζ+1) + r • j + s • ((2*ζ+1)*j)) :
    Algebra.trdeg k (periodField k (endoEntries N) t) ≤ ((3*t.card : ℕ) : Cardinal) := by
  have sq : (σ w)^2 = -3 := by rw [← map_pow, hw, map_neg, map_ofNat]
  have ne : σ w ≠ -σ w := by
    intro he
    have hz0 : σ w = 0 := by linear_combination he / 2
    rw [hz0] at sq
    norm_num at sq
  obtain ⟨_,anti,jsq⟩ := exceptionSpecialOriginN6 ζ j hζ hj hs
  obtain ⟨a,ha,swap,_⟩ := exceptionTwoReferenceN6 ρ (2*ζ+1) j
    ((pow_two j).symm.trans jsq) anti _ ne diag
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : k) (by decide : 0 < (2 : ℕ))
  have eq : (σ w)^2 = (algebraMap k K z)^2 := by rw [sq,← map_pow,hz,map_neg,map_ofNat]
  have root : ∃ u : k, algebraMap k K u = σ w := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h | h
    · exact ⟨z,h.symm⟩
    · exact ⟨-z,(map_neg _ _).trans h.symm⟩
  obtain ⟨u,hu⟩ := root
  let P : Frame K := !![a⁻¹,0;0,a]
  let Z : Frame K := !![σ w,0;0,-σ w]
  let J : Frame K := !![0,1;-1,0]
  have h := exceptionTwoNormalizeN6 (1 : Frame K) (ρ (2*ζ+1)) (ρ j)
    a (a^2) (σ w) (-σ w) Matrix.det_one ha rfl
    (by rw [diag,one_mul,mul_one]) (by rw [swap,one_mul,mul_one])
  have hp : P.det = 1 ∧ P * ρ (2*ζ+1) = Z * P ∧ P * ρ j = J * P := by
    simpa only [Matrix.mul_one] using h
  choose p q r s rep using basis
  let T := fun x => p x • (1 : Frame K) + q x • Z + r x • J + s x • (Z * J)
  have rel (x : D) : P * ρ x = T x * P := by
    conv_lhs => rw [rep x]
    rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,map_one,map_mul ρ (2*ζ+1) j]
    simp only [T,Matrix.mul_add,Matrix.add_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
    rw [← Matrix.mul_assoc P (ρ (2*ζ+1)),hp.2.1,hp.2.2,Matrix.mul_assoc Z P,hp.2.2,
      ← Matrix.mul_assoc Z J]
  apply firstManyUpper k N t
  intro i _
  refine ⟨P * U i,T,by rw [Matrix.det_mul,hp.1,det,one_mul]; exact one_ne_zero,?_,?_⟩
  · intro x b c
    refine ⟨(p x • (1 : Frame k) + q x • !![u,0;0,-u] + r x • !![0,1;-1,0] +
      s x • (!![u,0;0,-u] * !![0,1;-1,0]) : Frame k) b c, ?_⟩
    fin_cases b <;> fin_cases c <;>
      simp [T,Z,J,Matrix.mul_apply,Fin.sum_univ_two,Rat.smul_def,hu]
  · intro x
    rw [Matrix.mul_assoc,inter,← Matrix.mul_assoc,rel,Matrix.mul_assoc]

#print axioms firstQuaternionUpper
end Q484.Crystal.NeroFirstCopy


