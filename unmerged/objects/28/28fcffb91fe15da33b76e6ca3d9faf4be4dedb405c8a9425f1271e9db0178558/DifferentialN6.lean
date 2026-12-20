import Q484.TenBridge.Surface
import Q484.Rank.CounterGeometry

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve Q484.TenBridge CategoryTheory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section

/-- Pullback of dx/y under (-x, i y), in any module of differentials. -/
theorem cm_pullback {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (d : K →+ V) (x y i : K) (hi : i^2 = -1) :
    (i*y)⁻¹ • d (-x) = i • (y⁻¹ • d x) := by
  have hi' : i⁻¹ = -i := inv_eq_of_mul_eq_one_right (by
    rw [mul_neg, ← sq, hi, neg_neg])
  rw [map_neg, mul_inv, hi', neg_mul, neg_smul, smul_neg, neg_neg, smul_smul]

/-- The twist sends (x,y) to (x/5,y/(5r)); its differential multiplies
the chosen invariant differential by r. -/
theorem twist_pullback {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] (d : K →+ V) (x y r : K) :
    (y/(5*r))⁻¹ • d (x/5) = r • (y⁻¹ • d x) := by
  have he : (5 : K) • d (x/5) = d x := by
    have h := d.map_nsmul 5 (x/5)
    rw [nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num)] at h
    rw [show (5 : K) = ((5 : ℕ) : K) by norm_num, Nat.cast_smul_eq_nsmul]
    exact heq.symm
  rw [← he, smul_smul, smul_smul, inv_div]
  congr 1
  ring

theorem cm_on_twist {K : Type*} [Field K] [CharZero K]
    (x y i r : K) (h : y^2 = x^3 - 25*x) (hi : i^2 = -1) (hr : r^2 = 5) :
    (i*y)^2 = (-x)^3 - 25*(-x) ∧
    (y/(5*r))^2 = (x/5)^3 - x/5 ∧
    ((-x)/5, (i*y)/(5*r)) = (-(x/5), i*(y/(5*r))) := by
  constructor
  · rw [mul_pow, hi, h]
    ring
  constructor
  · rw [div_pow, mul_pow, hr, h]
    ring
  · rw [neg_div, mul_div_assoc]

local notation "Ω" => AlgebraicClosure ℚ

/- The actual twisted point and its CM image, with the first column
and the sign alternatives for an arbitrary normalized chart retained. -/
set_option maxHeartbeats 1600000 in
theorem differential_counter [DecidableEq Ω] (m : CounterModel) (nl : ShortNagellLutz)
    (r : Ω) (hr : r^2 = 5)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L]
    (C : (powerBaseObject m.E).parameters (Fin 1))
    (hc : (powerBaseObject m.E).goodParameters C)
    (log : (powerBaseObject m.E).points →+ (Fin 1 → L))
    (hn : (powerBaseObject m.E).normalizedLog p C log) :
    let x := counterTwist r hr counterP
    let J := ellipticCM algebraicI algebraicI_sq
    let e := (m.c.t Ω).symm.trans (extendedPoints m.E)
    let u := log (e x) 0
    let v := log (e (J x)) 0
    u ≠ 0 ∧ (v = algebraMap Ω L algebraicI * u ∨ v = -(algebraMap Ω L algebraicI) * u) ∧
      LinearIndependent ℚ ![u,v] ∧ (counterMatrix u v).rank = 1 ∧
      structuralRank ℚ (counterMatrix u v) = 2 := by
  intro x J e u v
  have hinf : ∀ n : ℤ, n • x = 0 → n = 0 :=
    counterTwist_infinite r hr (nagellLutz_specialize nl)
  have hu : u ≠ 0 := by
    intro hz
    apply nonTorsionLog _ p C hc log hn (e x) (fun n h => hinf n (e.injective (by
      rw [map_zsmul, map_zero]; exact h)))
    funext j
    rw [Subsingleton.elim j 0]
    exact hz
  obtain ⟨a,ha⟩ := ellipticScalarLog m.E (m.c.t Ω) m.hi C hc p log hn
  have hs (z : (descentCurve Ω).Point) : log (e (J z)) 0 = a * log (e z) 0 := ha z
  have hj : J (J x) = -x := ellipticCM_square algebraicI algebraicI_sq x
  have ha2 : a^2 = -1 := by
    have h := hs (J x)
    rw [hj, map_neg, hs x] at h
    have hneg : log (-e x) 0 = -log (e x) 0 := congrFun (map_neg log (e x)) 0
    have heq := hneg.symm.trans h
    apply mul_right_cancel₀ hu
    rw [sq, mul_assoc, neg_one_mul]
    exact heq.symm
  have hi : (algebraMap Ω L algebraicI)^2 = -1 := by
    rw [← map_pow, algebraicI_sq, map_neg, map_one]
  have hv : v = a * u := hs x
  rw [hv]
  have li := counter_linearIndependent hu ha2
  refine ⟨hu, ?_, li, counter_rank_one hu ha2, counter_structural _ _ li⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha2.trans hi.symm) with h | h
  · exact Or.inl (congrArg (· * u) h)
  · exact Or.inr (congrArg (· * u) h)

#print axioms differential_counter
#print axioms cm_pullback
#print axioms twist_pullback
#print axioms cm_on_twist
end
end Q484.Unnumbered
