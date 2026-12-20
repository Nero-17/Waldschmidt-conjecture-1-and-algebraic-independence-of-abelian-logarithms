import Q484.CrystalFull.JetModelPreSimple
import Q484.CrystalFull.JetModelStrict
namespace Q484.CrystalFull
open IsLocalRing Polynomial WeierstrassCurve.Affine
set_option maxHeartbeats 1000000
variable {A : Type} [CommRing A] [IsLocalRing A] [HenselianRing A (maximalIdeal A)]
    [DecidableEq (ResidueField A)]

theorem jetModelHenselUnit (p : A[X]) (unit : IsUnit p.leadingCoeff)
    (x : ResidueField A) (hx : (p.map (residue A)).eval x = 0)
    (sep : (p.map (residue A)).Separable) : ∃ a, p.eval a = 0 ∧ residue A a = x := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp unit
  have nu : IsUnit u := isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans hu⟩
  have hd : p.derivative.eval₂ (residue A) x ≠ 0 := by
    rw [← eval_map,← derivative_map]
    simpa using sep.aeval_derivative_ne_zero (show aeval x (p.map (residue A)) = 0 by simpa using hx)
  have hm := monic_mul_C_of_leadingCoeff_mul_eq_one hu
  obtain ⟨a,ha,ra⟩ := jetLabelSimpleRoot _ hm x (by
    rw [eval₂_mul,← eval_map,hx,zero_mul]) (by
    rw [derivative_mul,derivative_C,mul_zero,add_zero,eval₂_mul,eval₂_C]
    exact mul_ne_zero hd (nu.map _).ne_zero)
  rw [eval_mul,eval_C] at ha
  exact ⟨a,nu.mul_left_inj.mp (ha.trans (zero_mul u).symm),ra⟩

theorem jetModelPreLift (W : WeierstrassCurve A) 
    (n : ℕ) (unit : IsUnit (n:A))
    (sep : ((W.map (residue A)).preΨ n).Separable)
    (x y : ResidueField A) (h : (W.map (residue A)).toAffine.Nonsingular x y)
    (nt : (2:ℕ) • (Point.some x y h : (W.map (residue A)).toAffine.Point) ≠ 0)
    (hz : ((W.map (residue A)).ΨSq n).eval x = 0) :
    ∃ a b : A, residue A a = x ∧ residue A b = y ∧ W.toAffine.Equation a b ∧
      (W.preΨ n).eval a = 0 := by
  have hx := jetModelPreRoot _ n x y h nt hz
  rw [WeierstrassCurve.map_preΨ] at hx sep
  have hn : ((n:ℤ):ResidueField A) ≠ 0 := by simpa using (unit.map (residue A)).ne_zero
  have nz : ((n:ℤ):A) ≠ 0 := by simpa using unit.ne_zero
  have lead : IsUnit (W.preΨ n).leadingCoeff := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [leadingCoeff,← coeff_map,← WeierstrassCurve.map_preΨ,W.natDegree_preΨ nz,
      ← (W.map (residue A)).natDegree_preΨ hn,← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr ((W.map (residue A)).preΨ_ne_zero hn)
  obtain ⟨a,ha,ra⟩ := jetModelHenselUnit _ lead x hx sep
  obtain ⟨b,hb,rb⟩ := jetLabelHenselY W a y (by rw [ra]; exact h.1)
    (by rw [ra]; exact mt (jetModelNotTwo _ _ _ h).mpr nt)
  exact ⟨a,b,ra,rb,hb,ha⟩
end Q484.CrystalFull
