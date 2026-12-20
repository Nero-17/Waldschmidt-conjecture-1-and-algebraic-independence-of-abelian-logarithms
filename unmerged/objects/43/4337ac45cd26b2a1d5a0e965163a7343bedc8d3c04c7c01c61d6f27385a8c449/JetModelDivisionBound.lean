import Q484.CrystalFull.JetModelTinyBound
import Q484.CrystalFull.JetModelLiftAdd
namespace Q484.CrystalFull
open Q484.Height Q484.Crystal WeierstrassCurve.Affine Polynomial

theorem jetModelCountUpper {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)
    (n m : ℕ) (f : k[X])
    [Finite {P : D.toAffine.Point // m • P = 0}]
    (small : Nat.card {P : D.toAffine.Point // m • P = 0} ≤ m^2)
    (roots : ∀ P : D.toAffine.Point, n • P = 0 → m • P ≠ 0 →
      (2:ℕ) • P ≠ 0 ∧ affineCoords D.toAffine P false ∈ f.roots) :
    Finite {P : D.toAffine.Point // n • P = 0} ∧ Nat.card {P : D.toAffine.Point // n • P = 0} ≤ m^2 + f.roots.toFinset.card * 2 := by
  classical
  let T := D.toAffine.Point
  letI := WellOrderingRel.isWellOrder (α := T)
  letI : LinearOrder T := linearOrderOfSTO WellOrderingRel
  let s : {P : T // n • P = 0} → {P : T // m • P = 0} ⊕ (↥f.roots.toFinset × Bool) :=
    fun p => if h : m • p.val = 0 then .inl ⟨p.val,h⟩ else
      .inr (⟨_,Multiset.mem_toFinset.mpr (roots _ p.property h).2⟩,decide (p.val < -p.val))
  have inj : Function.Injective s := by
    intro p q eq
    unfold s at eq
    split at eq <;> split at eq
    · have ht := congrArg Subtype.val (Sum.inl.inj eq); exact Subtype.ext ht
    · contradiction
    · contradiction
    · rename_i hp hq
      obtain ⟨ex,sgn⟩ := Prod.mk.inj (Sum.inr.inj eq)
      have np : p.val ≠ 0 := fun h => hp (by rw [h,smul_zero])
      have nq : q.val ≠ 0 := fun h => hq (by rw [h,smul_zero])
      rcases (trace_slope_coordinate_iff D.toAffine p.val q.val np nq).mp
        (congrArg Subtype.val ex) with e|e
      · exact Subtype.ext e.symm
      have neq : p.val ≠ -p.val := by
        intro h
        apply (roots _ p.property hp).1
        rw [two_nsmul,← eq_neg_iff_add_eq_zero]
        exact h
      rw [e,neg_neg] at sgn
      rcases lt_or_gt_of_ne neq with h|h
      · simp [h,not_lt.mpr h.le] at sgn
      · simp [h,not_lt.mpr h.le] at sgn
  haveI : Finite {P : T // n • P = 0} := Finite.of_injective _ inj
  have le := Nat.card_le_card_of_injective s inj
  rw [Nat.card_sum,Nat.card_prod] at le
  rw [Nat.card_eq_fintype_card (α := ↥f.roots.toFinset),Fintype.card_coe,
    Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] at le
  exact ⟨inferInstance,le.trans (add_le_add_left small _)⟩

theorem jetModelDivisionBound {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k) (n : ℕ) (hn : (n:k) ≠ 0)
    (test : ∀ d : ℕ, (d:k) ≠ 0 → JetModelDivisionTest D d) :
    Finite (killedBy n D.toAffine.Point) ∧ Nat.card (killedBy n D.toAffine.Point) ≤ n^2 := by
  let m : ℕ := if Even n then 2 else 1
  have hm : m ∣ n := by
    unfold m
    split
    · next e => exact even_iff_two_dvd.mp e
    · exact one_dvd _
  have pos : 0 < m := by unfold m; split <;> decide
  have nz : ((n:ℤ):k) ≠ 0 := by simpa using hn
  have nf := D.preΨ_ne_zero nz
  have nm : (m:k) ≠ 0 := by
    obtain ⟨b,hb⟩ := hm
    intro e
    exact hn (by rw [hb,Nat.cast_mul,e,zero_mul])
  have dm : m ∣ 2 := by unfold m; split <;> simp
  obtain ⟨fin,sm⟩ := jetModelTinyBound D m dm nm (test m nm)
  obtain ⟨f,le⟩ := jetModelCountUpper D n m (D.preΨ n) sm (by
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
    | some x y h => exact jetModelPreRoot D n x y h nt ((test n hn x y h).mp hp))
  have de := D.natDegree_preΨ nz
  simp only [Int.natAbs_natCast,Int.even_natCast] at de
  refine ⟨f,le.trans ?_⟩
  have b := (D.preΨ n).roots.toFinset_card_le.trans (card_roots' _)
  have ml := Nat.le_of_dvd (Nat.pos_of_ne_zero (show n ≠ 0 from fun e => hn (by rw [e,Nat.cast_zero]))) hm
  have sq := Nat.pow_le_pow_left ml 2
  unfold m at sq ⊢
  by_cases e : Even n <;> simp only [e,if_true,if_false] at de sq ⊢ <;> omega
end Q484.CrystalFull
