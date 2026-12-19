import Q484.Katz.Entry77ColumnFull
import Q484.Katz.Entry77FixedSeriesUniform
import Q484.HeightComplex.PointManyGrid
import Q484.FourierCut.GridLift

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.JointCrystal Q484.FourierCut
open Q484.CrystalFull
variable {K F : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [Field F] [CharZero F]

theorem entry77GridUnit {p N : ℕ} (hp : p.Prime) (hπ : ‖(p:K)‖ < 1) (hn : ¬ p ∣ N) :
    ‖(N:K)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K N) (le_of_not_gt ?_)
  intro h
  have bez : (1:ℤ) = (p:ℤ)*p.gcdA N + (N:ℤ)*p.gcdB N := by
    simpa [(hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one] using Nat.gcd_eq_gcd_ab p N
  have eq := congrArg (fun a : ℤ => (a:K)) bez
  simp only [Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_natCast] at eq
  have bound (a : ℕ) (b : ℤ) (ha : ‖(a:K)‖ < 1) : ‖(a:K)*(b:K)‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one K b)) ha
  have hbad := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (bound _ (p.gcdA N) hπ) (bound _ (p.gcdB N) h))
  rw [← eq,norm_one] at hbad
  exact lt_irrefl _ hbad

theorem entry77GridScalar {d N p : ℕ} (h : Fin d ≃ Letter Unit)
    (U : Frame ℂ) (V : Unit → Frame ℂ)
    (τ : F →+* ℂ) (σ : F →+* K) (v : Values (F:=F) Entry77Labels)
    (E : Entry77Axes → EllipticChart Entry77Labels) (x : Fin (d+1) → Fin N)
    (grid : GridManyValues τ v (periodForms (manyPairIndex h) (manyPairPeriod h U V)
      (fun _ => false)) E (fun j => (Q484.FourierCut.gridPoint x j : ℂ)))
    (hp : p.Prime) (hπ : ‖(p:K)‖ < 1) (hn : ¬ p ∣ N) : ‖σ v.X‖ ≤ 1 := by
  have eq : v.X = ((x 0).val : F) / (N:F) := by
    apply τ.injective
    rw [grid.scalar,map_div₀,map_natCast,map_natCast]
    refine (entry77FullForms h U V (fun j => (Q484.FourierCut.gridPoint x j : ℂ))).1.trans ?_
    simp [Q484.FourierCut.gridPoint]
  rw [eq,map_div₀,map_natCast,map_natCast,norm_div,entry77GridUnit hp hπ hn,div_one]
  exact IsUltrametricDist.norm_natCast_le_one _ _

#print axioms entry77GridScalar
end Q484.Katz
