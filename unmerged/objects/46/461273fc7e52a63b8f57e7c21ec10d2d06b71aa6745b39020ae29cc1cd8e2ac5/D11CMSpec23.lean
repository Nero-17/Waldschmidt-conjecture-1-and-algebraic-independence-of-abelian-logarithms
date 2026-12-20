import Q484.TenBridge.D11CMCharts23

namespace Q484.TenBridge
open Q484.Geometry Q484.Local Q484.Curve Q484.Rank CategoryTheory AlgebraicGeometry
open MvPolynomial
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

/-- true is the chart Y=1 with coordinates X/Y,Z/Y.
false is the chart Z=1 with coordinates X/Z,Y/Z. -/
def d11CMrel23 (y : Bool) : MvPolynomial (Fin 2) Ω :=
  if y then X 1 - X 0 ^ 3 + X 0 * X 1 ^ 2 else X 1 ^ 2 - X 0 ^ 3 + X 0

def d11CMideal23 (y : Bool) := Ideal.span ({d11CMrel23 y} : Set (MvPolynomial (Fin 2) Ω))
abbrev D11CMRing23 (y : Bool) := MvPolynomial (Fin 2) Ω ⧸ d11CMideal23 y

def d11CMxy23 (y : Bool) (v : Fin 2 → Ω) : Fin 2 → Ω :=
  if y then ![algebraicI * v 0, -algebraicI * v 1] else ![-v 0, algebraicI * v 1]

def d11CMpoly23 (y : Bool) : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω :=
  aeval (if y then ![C algebraicI * X 0, -C algebraicI * X 1]
    else ![-X 0, C algebraicI * X 1])

theorem d11CMpreserve23 (y : Bool) :
    d11CMpoly23 y (d11CMrel23 y) =
      (if y then -C algebraicI else -1) * d11CMrel23 y := by
  have hi : (C algebraicI : MvPolynomial (Fin 2) Ω)^2 = -1 := by
    rw [← map_pow, algebraicI_sq, map_neg, map_one]
  cases y <;> simp only [d11CMrel23, d11CMpoly23, Bool.false_eq_true, ↓reduceIte, map_add, map_sub, map_pow, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, neg_sq, hi]
  all_goals
    try rw [show (C algebraicI : MvPolynomial (Fin 2) Ω)^3 = -C algebraicI by
      rw [pow_succ,hi,neg_one_mul]]
    ring

def d11CMpull23 (y : Bool) : D11CMRing23 y →ₐ[Ω] D11CMRing23 y :=
  Ideal.Quotient.liftₐ (d11CMideal23 y)
    ((Ideal.Quotient.mkₐ Ω (d11CMideal23 y)).comp (d11CMpoly23 y)) (by
      let f := (Ideal.Quotient.mkₐ Ω (d11CMideal23 y)).comp (d11CMpoly23 y)
      have h : d11CMideal23 y ≤ RingHom.ker f.toRingHom := by
        change Ideal.span ({d11CMrel23 y} : Set (MvPolynomial (Fin 2) Ω)) ≤ RingHom.ker f.toRingHom
        apply Ideal.span_le.mpr
        intro p hp
        obtain rfl := Set.mem_singleton_iff.mp hp
        change Ideal.Quotient.mkₐ Ω (d11CMideal23 y) (d11CMpoly23 y (d11CMrel23 y)) = 0
        rw [d11CMpreserve23]
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      exact fun p hp => h hp)

def d11CMSpec23 (y : Bool) :
    Over.mk (chartBase Ω (D11CMRing23 y)) ⟶ Over.mk (chartBase Ω (D11CMRing23 y)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (d11CMpull23 y).toRingHom)) (by
    change Spec.map _ ≫ chartBase Ω (D11CMRing23 y) = chartBase Ω (D11CMRing23 y)
    rw [chartBase, ← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact (d11CMpull23 y).commutes a)

theorem d11CMeval23 (y : Bool) (v : D11CMRing23 y →ₐ[Ω] Ω) (j : Fin 2) :
    let q := Ideal.Quotient.mkₐ Ω (d11CMideal23 y)
    v (d11CMpull23 y (q (X j))) = d11CMxy23 y (fun k => v (q (X k))) j := by
  let q := Ideal.Quotient.mkₐ Ω (d11CMideal23 y)
  change v (q (d11CMpoly23 y (X j))) = d11CMxy23 y (fun k => v (q (X k))) j
  have ha : v (q (C algebraicI)) = algebraicI := by
    exact (v.comp q).commutes algebraicI
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> cases y <;> simp only [d11CMpoly23,d11CMxy23,Bool.false_eq_true,↓reduceIte,aeval_X,Matrix.cons_val_zero,Matrix.cons_val_one,map_mul,map_neg,ha]

#print axioms d11CMSpec23
#print axioms d11CMeval23
end
end Q484.TenBridge
