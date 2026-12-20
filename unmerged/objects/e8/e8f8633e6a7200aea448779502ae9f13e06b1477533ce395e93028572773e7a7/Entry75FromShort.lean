import Q484.HeightFull.GridModelEquiv
import Q484.SignedFull.DirectPsiManyCoordPeriod
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Signed.Direct
open scoped PeriodPair
set_option maxHeartbeats 1800000
noncomputable section
variable (W : WeierstrassCurve ℂ) [W.IsElliptic]
local notation "D" => (markedShort (W.c₄/12) (W.c₆/216))

def entry75ShortEquiv : W.toAffine.Point ≃+ (D).Point := by
  haveI : (D).IsElliptic := by
    rw [← psiShortChange_eq]
    infer_instance
  exact gridModelEquiv W.toAffine D rfl rfl rfl
    (by simp only [markedShort]; ring) (by simp only [markedShort]; ring)

theorem entry75FromShort (exp : ℂ →+ W.toAffine.Point) (L : PeriodPair)
    (short : ∀ v ∉ L.lattice, ∃ hn : (D).Nonsingular (℘[L] v) (℘'[L] v / 2),
      entry75ShortEquiv W (exp v) = .some _ _ hn) :
    ∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn := by
  intro v hv x y
  obtain ⟨hn,he⟩ := short v hv
  rw [← (entry75ShortEquiv W).symm_apply_apply (exp v),he]
  have hy : y = ℘'[L] v / 2 - (W.a₁*x + W.a₃)/2 := by unfold y; ring
  rw [hy]
  exact ⟨_,rfl⟩

theorem entry75LongExp (π : ℂ →+ (D).Point) (L : PeriodPair)
    (surj : Function.Surjective π) (ker : ∀ v, π v = 0 ↔ v ∈ L.lattice)
    (short : ∀ v ∉ L.lattice, ∃ hn : (D).Nonsingular (℘[L] v) (℘'[L] v / 2),
      π v = .some _ _ hn) :
    ∃ exp : ℂ →+ W.toAffine.Point, Function.Surjective exp ∧
      (∀ v, exp v = 0 ↔ v ∈ L.lattice) ∧ ∀ v ∉ L.lattice,
      let x := ℘[L] v - W.b₂ / 12
      let y := (℘'[L] v - W.a₁*x - W.a₃) / 2
      ∃ hn : W.toAffine.Nonsingular x y, exp v = .some x y hn := by
  let e := entry75ShortEquiv W
  refine ⟨e.symm.toAddMonoidHom.comp π,e.symm.surjective.comp surj,?_,?_⟩
  · intro v
    change e.symm (π v) = 0 ↔ _
    rw [← ker v,← map_zero e.symm,e.symm.injective.eq_iff]
  apply entry75FromShort
  intro v hv
  change ∃ hn : (D).Nonsingular (℘[L] v) (℘'[L] v / 2), e (e.symm (π v)) = .some _ _ hn
  rw [e.apply_symm_apply]
  exact short v hv
#print axioms entry75FromShort
#print axioms entry75LongExp
end
end Q484.JointCrystal

