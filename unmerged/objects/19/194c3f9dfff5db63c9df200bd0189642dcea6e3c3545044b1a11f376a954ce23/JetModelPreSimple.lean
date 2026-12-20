import Q484.CrystalFull.JetModelCountPairs
import Q484.CrystalFull.JetModelDivisionIdeal
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] [DecidableEq k]

theorem jetModelNotTwo (D : WeierstrassCurve k) (x y : k) (h : D.toAffine.Nonsingular x y) :
    (2:ℕ) • (Point.some x y h : D.toAffine.Point) = 0 ↔ 2*y + D.a₁*x + D.a₃ = 0 := by
  rw [two_nsmul,← eq_neg_iff_add_eq_zero,Point.neg_some,Point.some.injEq,
    and_iff_right rfl,negY]
  constructor <;> intro e <;> linear_combination e

theorem jetModelPreRoot (D : WeierstrassCurve k) (n : ℕ) (x y : k)
    (h : D.toAffine.Nonsingular x y)
    (nt : (2:ℕ) • (Point.some x y h : D.toAffine.Point) ≠ 0)
    (hz : (D.ΨSq n).eval x = 0) : (D.preΨ n).eval x = 0 := by
  have ne := mt (jetModelNotTwo D x y h).mpr nt
  rw [WeierstrassCurve.ΨSq,eval_mul,eval_pow] at hz
  by_cases even : Even (n : ℤ)
  · rw [if_pos even,← jetModelTwoSquare D x y h.1] at hz
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ ne))
  · simpa [even] using hz

theorem jetModelPreSimple (D : WeierstrassCurve k) (n : ℕ) (hn : (n:k) ≠ 0)
    (card : Nat.card {P : D.toAffine.Point // n • P = 0} = n^2)
    (small : ∀ m : ℕ, m ∣ n → Nat.card {P : D.toAffine.Point // m • P = 0} = m^2)
    (crit : ∀ x y : k, ∀ h : D.toAffine.Nonsingular x y,
      n • (Point.some x y h : D.toAffine.Point) = 0 → (D.ΨSq n).eval x = 0) :
    (D.preΨ n).Separable := by
  let m : ℕ := if Even n then 2 else 1
  have hm : m ∣ n := by
    unfold m
    split
    · next e => exact even_iff_two_dvd.mp e
    · exact one_dvd _
  have pos : 0 < m := by unfold m; split <;> decide
  have nz : ((n:ℤ):k) ≠ 0 := by simpa using hn
  have nf := D.preΨ_ne_zero nz
  have le := jetModelCountPairs D n m pos (D.preΨ n) card (small m hm) (by
    intro P hp hq
    have nt : (2:ℕ) • P ≠ 0 := by
      intro h
      apply hq
      have e : m = Nat.gcd 2 n := by
        by_cases he : Even n
        · rw [Nat.gcd_eq_left (even_iff_two_dvd.mp he),show m = 2 from if_pos he]
        · rw [show m = 1 from if_neg he]
          exact (Nat.prime_two.coprime_iff_not_dvd.mpr (mt even_iff_two_dvd.mpr he)).gcd_eq_one.symm
      rw [e]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp))
    refine ⟨nt,(mem_roots nf).mpr ?_⟩
    cases P with
    | zero => exact (nt (show (2:ℕ) • (0 : D.toAffine.Point) = 0 by simp)).elim
    | some x y h => exact jetModelPreRoot D n x y h nt (crit x y h hp))
  have de := D.natDegree_preΨ nz
  simp only [Int.natAbs_natCast,Int.even_natCast] at de
  have eq : (D.preΨ n).roots.toFinset.card = (D.preΨ n).natDegree := by
    refine le_antisymm (((D.preΨ n).roots.toFinset_card_le).trans (card_roots' _)) ?_
    unfold m at le
    have aux (a b c d : ℕ) (l : a ≤ b + c * 2) (r : d = (a-b)/2) : d ≤ c := by omega
    by_cases hn' : Even n
    · rw [if_pos hn'] at le de
      exact aux (n^2) 4 _ _ le de
    · rw [if_neg hn'] at le de
      exact aux (n^2) 1 _ _ le de
  have ec := le_antisymm (card_roots' _) (eq.symm.le.trans ((D.preΨ n).roots.toFinset_card_le))
  exact (nodup_roots_iff_of_splits nf (splits_iff_card_roots.mpr ec)).mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp (eq.trans ec.symm))
end Q484.CrystalFull
