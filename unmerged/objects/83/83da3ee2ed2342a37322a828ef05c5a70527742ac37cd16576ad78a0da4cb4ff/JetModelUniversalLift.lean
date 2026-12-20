import Q484.CrystalFull.JetModelHenselCharts
namespace Q484.CrystalFull
open IsLocalRing WeierstrassCurve.Affine Polynomial
set_option maxHeartbeats 1000000
theorem jetModelUniversalLift {A : Type} [CommRing A] [IsLocalRing A]
    [HenselianRing A (maximalIdeal A)] [DecidableEq (ResidueField A)]
    (W : WeierstrassCurve A) [W.IsElliptic]
    (n : ℕ) (unit : IsUnit (n:A))
    (card : ∀ m : ℕ, m ∣ n → Nat.card {P : (W.map (residue A)).toAffine.Point // m • P = 0} = m^2)
    (special : JetModelDivisionTest (W.map (residue A)) n)
    (P : (W.map (residue A)).toAffine.Point) (hp : n • P = 0) (np : P ≠ 0) :
    ∃ a b : A, residue A a = Q484.Crystal.affineCoords _ P false ∧
      residue A b = Q484.Crystal.affineCoords _ P true ∧
      ∀ (F : Type) [Field F] [DecidableEq F] (ι : A →+* F), JetModelDivisionTest (W.map ι) n →
        ∃ hs : (W.map ι).toAffine.Nonsingular (ι a) (ι b),
          n • (Point.some _ _ hs : (W.map ι).toAffine.Point) = 0 := by
  cases P with
  | zero => exact (np rfl).elim
  | some x y h =>
    by_cases ht : (2:ℕ) • (Point.some x y h : (W.map (residue A)).toAffine.Point) = 0
    · have dvd : 2 ∣ n := by
        by_contra hn
        have e := addOrderOf_dvd_iff_nsmul_eq_zero.mp (Nat.dvd_gcd
          (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp))
        rw [(Nat.prime_two.coprime_iff_not_dvd.mpr hn).gcd_eq_one,one_smul] at e
        exact np e
      have u : IsUnit (2:A) := isUnit_of_dvd_unit (by
        obtain ⟨b,e⟩ := dvd
        exact ⟨(b:A),by rw [e,Nat.cast_mul,Nat.cast_ofNat]⟩) unit
      obtain ⟨a,b,ra,rb,eq,hb⟩ := jetModelTwoLift W u x y h ht
      refine ⟨a,b,ra,rb,?_⟩
      intro F _ _ ι generic
      have hs := equation_iff_nonsingular.mp (eq.map ι)
      refine ⟨hs,jetLabelMultiple dvd ((jetModelNotTwo _ _ _ hs).mpr ?_)⟩
      simpa only [map_add,map_mul,map_ofNat,map_zero,WeierstrassCurve.map,WeierstrassCurve.toAffine] using congrArg ι hb
    have nonzero : (n : ResidueField A) ≠ 0 := by simpa using (unit.map (residue A)).ne_zero
    have sep := jetModelPreSimple _ n nonzero (card n (dvd_refl _)) card
      (fun a b p => (special a b p).mp)
    obtain ⟨a,b,ra,rb,eq,hx⟩ := jetModelPreLift W n unit sep x y h ht ((special x y h).mp hp)
    refine ⟨a,b,ra,rb,?_⟩
    intro F _ _ ι generic
    have hs := equation_iff_nonsingular.mp (eq.map ι)
    refine ⟨hs,(generic _ _ hs).mpr ?_⟩
    rw [WeierstrassCurve.ΨSq,eval_mul,eval_pow,WeierstrassCurve.map_preΨ,
      eval_map_apply,hx,map_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
end Q484.CrystalFull
