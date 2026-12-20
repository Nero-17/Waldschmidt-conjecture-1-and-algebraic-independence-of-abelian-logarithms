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


variable {I J V D : Type} [DecidableEq X] {r : ℕ} [Fintype (Word I J r)]

theorem gridPolynomialMass (σ : F →ₐ[ℚ] ℂ)
    (places : Finset V) (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : D → List Z) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (v : ↥places) (l : D × Y) (k : Y)
    {B : ℝ} (hb : 0 ≤ B) (hi : ∀ x, ‖σ (input x k)‖ ≤ B)
    (R : Z → ℝ) (hr : ∀ t, 0 ≤ R t)
    (hp : ∀ t x, ∑ y, nodeMass σ 1 (poly v t x y) ≤ R t) :
    ∑ b, nodeMass σ 1 (gridPolynomial places poly z words out input v.val l k b) ≤
      ‖σ z‖ * (∑ b, ∑ x, ‖σ (out b l.2 x)‖) * (((words l.1).map R).prod * B) := by
  have hw := gridNodeWord σ (poly v) (input.map C) (words l.1) k hb
    (fun x => (gridNodeConst σ _).trans (hi x)) R hr hp
  have hn : 0 ≤ ((words l.1).map R).prod := List.prod_nonneg fun _ ht => by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
    exact hr t
  rw [gridPolynomial_at,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [mul_assoc]
  refine (gridNodeMul σ _ _).trans (mul_le_mul (gridNodeConst σ z) ?_
    (nodeMass_pos₀ _ _ _) (norm_nonneg _))
  exact (gridNodeMatrix σ ((out b).map C) _ l.2 k hw).trans
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x _ => gridNodeConst σ _) (mul_nonneg hn hb))

theorem gridPolynomialMassBits (σ : F →ₐ[ℚ] ℂ)
    (places : Finset V) (poly : ↥places → Z → Matrix X X (MvPolynomial (MarkParam I J) F))
    (z : F) (words : D → List Z) (out : Word I J r → Matrix Y X F) (input : Matrix X Y F)
    (v : ↥places) (l : D × Y) (k : Y)
    {a b c H : ℝ} (hz : ‖σ z‖ ≤ (2:ℝ)^a)
    (ho : (∑ w, ∑ x, ‖σ (out w l.2 x)‖) ≤ (2:ℝ)^b)
    (hi : ∀ x, ‖σ (input x k)‖ ≤ (2:ℝ)^c)
    (R : Z → ℝ) (hp : ∀ t x, ∑ y, nodeMass σ 1 (poly v t x y) ≤ (2:ℝ)^(R t))
    (hh : a+b+(((words l.1).map R).sum+c) ≤ H) :
    ∑ w, nodeMass σ 1 (gridPolynomial places poly z words out input v.val l k w) ≤ (2:ℝ)^H := by
  have he (s : List Z) : (s.map fun t => (2:ℝ)^(R t)).prod = (2:ℝ)^(s.map R).sum := by
    induction s with
    | nil => simp
    | cons t s ih => simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
  refine (gridPolynomialMass σ places poly z words out input v l k (by positivity) hi
    (fun t => (2:ℝ)^(R t)) (fun _ => by positivity) hp).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hh)
  rw [he,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_add (by norm_num : (0:ℝ)<2),
    Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hz ho (by positivity) (by positivity)) (by positivity)

#print axioms gridPolynomialMassBits
end Q484.Signed.Direct
