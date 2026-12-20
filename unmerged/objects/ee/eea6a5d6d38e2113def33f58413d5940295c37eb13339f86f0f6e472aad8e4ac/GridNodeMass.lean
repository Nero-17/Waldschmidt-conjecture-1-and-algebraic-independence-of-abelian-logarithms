import Q484.SignedFull.DirectGridPolynomial
import Q484.Smooth.SimplexMass
import Q484.HeightGrid.ArchMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Tensor Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
open scoped Classical
variable {F A X Y Z : Type} [Field F] [CharZero F] [Fintype X]
set_option maxHeartbeats 2000000

theorem gridNodeSimplex (σ : F →ₐ[ℚ] ℂ) (p : MvPolynomial A F) :
    nodeMass σ 1 p = simplexMass (MvPolynomial.map σ.toRingHom p) := by
  have h : (MvPolynomial.map σ.toRingHom p).support = p.support := by
    ext d
    simp only [mem_support_iff,coeff_map, map_ne_zero_iff _ σ.injective]
  simp only [nodeMass,simplexMass,h,coeff_map,Nat.cast_one,one_pow,Finset.prod_const_one,mul_one]
  rfl

theorem gridNodeConst (σ : F →ₐ[ℚ] ℂ) (a : F) :
    nodeMass σ 1 (C a : MvPolynomial A F) ≤ ‖σ a‖ := by
  rw [gridNodeSimplex,MvPolynomial.map_C]
  exact simplexMass_C _

theorem gridNodeMul (σ : F →ₐ[ℚ] ℂ) (p q : MvPolynomial A F) :
    nodeMass σ 1 (p*q) ≤ nodeMass σ 1 p * nodeMass σ 1 q := by
  rw [gridNodeSimplex,gridNodeSimplex,gridNodeSimplex,map_mul]
  exact simplexMass_mul _ _

theorem gridNodeMatrix (σ : F →ₐ[ℚ] ℂ) (p : Matrix Y X (MvPolynomial A F))
    (q : Matrix X Z (MvPolynomial A F)) (i : Y) (j : Z) {B : ℝ}
    (h : ∀ x, nodeMass σ 1 (q x j) ≤ B) :
    nodeMass σ 1 ((p*q) i j) ≤ (∑ x, nodeMass σ 1 (p i x)) * B := by
  rw [Matrix.mul_apply,gridNodeSimplex,map_sum,Finset.sum_mul]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← gridNodeSimplex]
  exact (gridNodeMul _ _ _).trans (mul_le_mul_of_nonneg_left (h x) (nodeMass_pos₀ _ _ _))

theorem gridNodeWord [DecidableEq X] (σ : F →ₐ[ℚ] ℂ)
    (p : Z → Matrix X X (MvPolynomial A F)) (q : Matrix X Y (MvPolynomial A F))
    (l : List Z) (j : Y) {B : ℝ} (hb : 0 ≤ B) (h : ∀ x, nodeMass σ 1 (q x j) ≤ B)
    (R : Z → ℝ) (hr : ∀ t, 0 ≤ R t) (hp : ∀ t x, ∑ y, nodeMass σ 1 (p t x y) ≤ R t) :
    ∀ x, nodeMass σ 1 (((l.map p).prod * q) x j) ≤ (l.map R).prod * B := by
  induction l with
  | nil => simpa using h
  | cons a l ih =>
    intro x
    rw [List.map_cons,List.prod_cons,Matrix.mul_assoc,List.map_cons,List.prod_cons,mul_assoc]
    have hn : 0 ≤ (l.map R).prod := List.prod_nonneg fun _ ht => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
      exact hr t
    exact (gridNodeMatrix σ _ _ _ j ih).trans
      (mul_le_mul_of_nonneg_right (hp a x) (mul_nonneg hn hb))

end Q484.Signed.Direct
