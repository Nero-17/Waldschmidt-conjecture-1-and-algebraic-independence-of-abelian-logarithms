import Q484.CrystalFull.JetModelSplitRing
namespace Q484.CrystalFull
open Q484.Crystal WeierstrassCurve.Affine
set_option maxHeartbeats 1300000
theorem jetModelAffineBijective {I F : Type} [Finite I] [Field F] [DecidableEq F]
    (E : WeierstrassCurve F) [E.IsElliptic] (n : ℕ) (unit : (n:F) ≠ 0)
    (count : ∀ p, TraceTorsionCount.{0} p) (size : Nat.card I + 1 = n^2)
    (s : I → {P : E.toAffine.Point // n • P = 0 ∧ P ≠ 0})
    (inj : Function.Injective s) : Function.Bijective s := by
  classical
  let L := AlgebraicClosure F
  letI := ringChar.charP L
  let j := algebraMap F L
  have nz : (n:L) ≠ 0 := by simpa using (map_ne_zero_iff j j.injective).mpr unit
  have hn : 0 < n := Nat.pos_of_ne_zero (fun e => unit (by rw [e,Nat.cast_zero]))
  obtain ⟨fin,sz⟩ := jetModelAffineSize hn (count (ringChar L) L (E.map j) n hn
    (mt (CharP.cast_eq_zero_iff L (ringChar L) n).mpr nz))
  let r := Point.map (W' := E.toAffine) (Algebra.ofId F L)
  have ri := Point.map_injective (W' := E.toAffine) (Algebra.ofId F L)
  let t : {P : E.toAffine.Point // n • P = 0 ∧ P ≠ 0} →
      {P : (E.map j).toAffine.Point // n • P = 0 ∧ P ≠ 0} :=
    fun p => ⟨r p.val, (map_nsmul r n p.val).symm.trans ((congrArg r p.property.1).trans (map_zero r)),
      fun h => p.property.2 (ri (show r p.val = r 0 from h.trans (map_zero r).symm))⟩
  have ti : Function.Injective t := by
    intro p q h
    have e := congrArg Subtype.val h
    exact Subtype.ext (ri e)
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite {P : (E.map j).toAffine.Point // n • P = 0 ∧ P ≠ 0}
  have b : Function.Bijective (t ∘ s) := Fintype.bijective_iff_injective_and_card.mpr
    ⟨ti.comp inj,by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]; exact Nat.add_right_cancel (size.trans sz.symm)⟩
  refine ⟨inj,fun p => ?_⟩
  obtain ⟨i,h⟩ := b.2 (t p)
  exact ⟨i,ti h⟩
end Q484.CrystalFull
