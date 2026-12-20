import Q484.Signed.BernardiShortHom
import Q484.Signed.RationalVeloImage
import Q484.HeightFull.MarkedGroundUnitGood
import Q484.HeightFull.MarkedCurvePoints
namespace Q484.Height
open Q484.Signed Q484.HeightFull
open scoped Classical
variable {I : Type} [Fintype I]

theorem rankMultipleFree {G : Type*} [AddCommGroup G] {P : I → G}
    (free : LinearIndependent ℤ P) (n : ℕ) (hn : 0 < n) :
    LinearIndependent ℤ (fun i => n • P i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  have eq : ∑ j, (a j * (n : ℤ)) • P j = 0 := by
    simpa only [mul_smul, natCast_zsmul] using h
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp free _ eq i)).resolve_right
    (Int.natCast_ne_zero.mpr hn.ne')

theorem rankMultipleImageFree {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {P : I → G} (free : LinearIndependent ℤ P) (n : ℕ) (hn : 0 < n)
    (f : G →+ H) (inj : Function.Injective f) :
    LinearIndependent ℤ (fun i => f (n • P i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a h i
  apply Fintype.linearIndependent_iff.mp (rankMultipleFree free n hn) a _ i
  apply inj
  simpa only [map_sum,map_zsmul,map_zero] using h

variable (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (n : ℕ) (hn : 0 < n) (K : Type) [Field K] [CharZero K]

include free hn in
theorem rankBernardiMultipleFree :
    LinearIndependent ℤ (fun i => bernardiShortPoint W hW K (n • P i)) := by
  let f : (W.map (Int.castRingHom ℚ)).Point →+
      ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point :=
    { toFun := bernardiShortPoint W hW K
      map_zero' := rfl
      map_add' := bernardi_short_add W hW K }
  exact rankMultipleImageFree free n hn f (bernardi_short_injective W hW K)

include free hn in
theorem rankMarkedMultipleFree {g₂ g₃ : K}
    (f : ((bernardiCurve W).map (algebraMap ℚ K)).toAffine.Point →+ (markedShort g₂ g₃).Point)
    (inj : Function.Injective f) :
    LinearIndependent ℤ (fun i => f (bernardiShortPoint W hW K (n • P i))) := by
  simpa only [one_smul] using rankMultipleImageFree
    (rankBernardiMultipleFree W hW P free n hn K) 1 Nat.one_pos f inj

#print axioms rankMultipleFree
#print axioms rankBernardiMultipleFree
#print axioms rankMarkedMultipleFree
end Q484.Height
