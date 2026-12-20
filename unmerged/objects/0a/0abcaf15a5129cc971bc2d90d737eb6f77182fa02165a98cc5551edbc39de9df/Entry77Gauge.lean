import Mathlib
namespace Q484.Katz
noncomputable section
variable {R : Type*} [CommRing R] [CharZero R] [Algebra ℚ R]

def entry77GaugeR (x : R) : R := (1 - 2*x) * algebraMap ℚ R (1/3)
def entry77GaugeU (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1,0;entry77GaugeR x,1]
def entry77GaugeA (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![entry77GaugeR x,1;x*(x-1)*algebraMap ℚ R (1/3) - entry77GaugeR x ^ 2,-entry77GaugeR x]

theorem entry77Gauge (D : R →+ R)
    (prodRule : ∀ a b, D (a*b) = D a * b + a * D b)
    (x : R) (dx : D x = 2*x*(x-1)) (Y : Matrix (Fin 2) (Fin 2) R)
    (hy : Y.map D = entry77GaugeA x * Y) :
    (entry77GaugeU x * Y).map D = !![0,1;-(x*(x-1)),0] * (entry77GaugeU x * Y) := by
  have h3 : 3 * algebraMap ℚ R (1/3) = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using
      congrArg (algebraMap ℚ R) (show (3:ℚ)*(1/3) = 1 by norm_num)
  have h1 : D 1 = 0 := by
    have h := prodRule 1 1
    rw [one_mul,mul_one,one_mul] at h
    exact (left_eq_add.mp h)
  have hr : 3 * entry77GaugeR x = 1 - 2*x := by
    unfold entry77GaugeR
    linear_combination (1 - 2*x) * h3
  have hd : 3 * D (entry77GaugeR x) = -(2 * (2*x*(x-1))) := by
    have h := congrArg D hr
    simp only [show (3:R) = 1+1+1 by norm_num,show (2:R) = 1+1 by norm_num,
      add_mul,one_mul,map_add,map_sub,h1,dx] at h
    linear_combination h
  ext i j
  have h₀ := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 0 j) hy
  have h₁ := congrArg (fun M : Matrix (Fin 2) (Fin 2) R => M 1 j) hy
  simp [Matrix.vecMul,dotProduct,Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two,entry77GaugeA] at h₀ h₁
  fin_cases i
  · simpa [Matrix.vecMul,dotProduct,Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two,entry77GaugeU] using h₀
  · simp [Matrix.vecMul,dotProduct,Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two,entry77GaugeU,map_add,prodRule,h₀,h₁]
    have hd' : D (entry77GaugeR x) = -(2 * (2*x*(x-1))) * algebraMap ℚ R (1/3) := by
      linear_combination algebraMap ℚ R (1/3) * hd - D (entry77GaugeR x) * h3
    rw [hd']
    simp only [one_div] at h3 ⊢
    linear_combination -(x*(x-1)*Y 0 j) * h3

theorem entry77GaugeRight (D : R →+ R)
    (prodRule : ∀ a b, D (a*b) = D a * b + a * D b)
    (x : R) (dx : D x = 2*x*(x-1)) (Y : Matrix (Fin 2) (Fin 2) R)
    (hy : Y.map D = entry77GaugeA x * Y)
    (C : Matrix (Fin 2) (Fin 2) R) (hC : ∀ i j, D (C i j) = 0) :
    (entry77GaugeU x * Y * C).map D =
      !![0,1;-(x*(x-1)),0] * (entry77GaugeU x * Y * C) := by
  rw [← Matrix.mul_assoc, ← entry77Gauge D prodRule x dx Y hy]
  generalize entry77GaugeU x * Y = H
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, prodRule, hC,
    mul_zero,add_zero]

#print axioms entry77Gauge
#print axioms entry77GaugeRight
end
end Q484.Katz


