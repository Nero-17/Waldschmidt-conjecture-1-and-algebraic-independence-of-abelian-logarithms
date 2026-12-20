import Q484.CrystalFull.JetModelJinFirst
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] [DecidableEq k] (D : WeierstrassCurve k)

theorem jetModelJinNonTwo (x y : k) (h : D.toAffine.Nonsingular x y)
    (d : 2*y+D.a₁*x+D.a₃ ≠ 0) (n : ℕ) :
    n • (Point.some x y h : D.toAffine.Point) = 0 ↔ jetModelWard D x y n = 0 := by
  classical
  let P : D.toAffine.Point := Point.some x y h
  let w : ℕ → k := fun i => jetModelWard D x y i
  change n • P = 0 ↔ w n = 0
  by_cases hn : n = 0
  · subst n; simp [w,jetModelWard]
  by_cases existsZ : ∃ i : ℕ, 0 < i ∧ (i • P = 0 ∨ w i = 0)
  · let t := Nat.find existsZ
    have ht : 0 < t ∧ (t • P = 0 ∨ w t = 0) := Nat.find_spec existsZ
    have prior : ∀ i : ℕ, 0 < i → i < t → i • P ≠ 0 ∧ w i ≠ 0 := by
      intro i hi lt
      exact not_or.mp (fun e => Nat.find_min existsZ lt ⟨hi,e⟩)
    have h3 : 3 ≤ t := by
      have ne1 : t ≠ 1 := by
        intro e
        have q := ht.2
        rw [e] at q
        simp [P,w,jetModelWard] at q
      have ne2 : t ≠ 2 := by
        intro e
        have q := ht.2
        rw [e] at q
        rcases q with a|a
        · exact d ((jetModelNotTwo D x y h).mp a)
        · exact d (by simpa [w,jetModelWard] using a)
      omega
    have first : t • P = 0 ↔ w t = 0 := by
      have e := jetModelJinFirst D x y h d (t-3)
      dsimp only at e
      rw [Nat.sub_add_cancel h3] at e
      exact e prior
    have zero : t • P = 0 := ht.2.elim id first.mpr
    have div := addOrderOf_dvd_iff_nsmul_eq_zero.mpr zero
    have eq : addOrderOf P = t := by
      refine le_antisymm (Nat.le_of_dvd ht.1 div) (le_of_not_gt ?_)
      intro lt
      exact (prior _ (Nat.pos_of_dvd_of_pos div ht.1) lt).1
        (addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl)
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero,eq]
    exact (jetModelWardPeriod D x y h d t h3 (first.mp zero) (fun i a b => (prior i a b).2) n).symm
  · exact iff_of_false (fun z => existsZ ⟨n,by omega,.inl z⟩)
      (fun z => existsZ ⟨n,by omega,.inr z⟩)

theorem jetModelJin (n : ℕ) : JetModelDivisionTest D n := by
  apply jetModelJinOfPre
  intro x y h ht
  have d := mt (jetModelNotTwo D x y h).mpr ht
  rw [jetModelJinNonTwo D x y h d,jetModelWardPre D x y h,mul_eq_zero]
  exact or_iff_left (by split; exact d; exact one_ne_zero)
end Q484.CrystalFull
