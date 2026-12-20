import Q484.MixedSlots.ThreeShiftPoleLongN7
import Q484.MixedSlots.ThreeGridZeroPatchCountN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.Height Q484.JointCrystal Q484.Smooth Q484.Local Q484.Arch
open scoped Classical
attribute [local instance] jetAdditive
set_option maxHeartbeats 2300000

theorem threeGridZeroHitUnionN7 {m k d : ℕ} [NeZero (m^k)]
    {B V W : Type} [Nonempty B] [Fintype B]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : B → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (D : ∀ i, Finset (WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)))
    (slot : B → Fin 2 ↪ Fin d)
    {E : V ⊕ W → B → Type} [∀ v i, AddCommGroup (E v i)]
    (place : ∀ v i, WeierstrassCurve.Affine.Point ((curve i).baseChange Ω) →+ E v i)
    (hp : ∀ v i, Function.Injective (place v i))
    (base : ∀ v i, E v i)
    {M : V → Type} [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)]
    [∀ v, CharZero (M v)] [∀ v, DecidableEq (M v)]
    (model : ∀ v, B → WeierstrassCurve.Affine (M v))
    (j : ∀ v l, E (.inl v) l →+ (model v l).Point)
    (hj : ∀ v l, Function.Injective (j v l))
    (integral : ∀ v l, ‖(model v l).a₁‖ ≤ 1 ∧ ‖(model v l).a₂‖ ≤ 1 ∧ ‖(model v l).a₃‖ ≤ 1 ∧
      ‖(model v l).a₄‖ ≤ 1 ∧ ‖(model v l).a₆‖ ≤ 1)
    (radius : V → ℝ) (hr : ∀ v, 0 ≤ radius v)
    (hs : ∀ v, radius v < ‖((m^k:ℕ):M v)‖)
    (J : ℕ) (perm : V → Equiv.Perm (Multiplicative (Fin d → ZMod (m^k))))
    {r fee : ℕ} (size : (∑ i, (D i).card) * r^31 ≤ fee * (m^k)^2) :
    let G := Multiplicative (Fin d → ZMod (m^k))
    let L := threeShiftPoleLabelsN7 D
    let a := threeShiftPoleCenterN7 D place base
    let c := (∑ i, (D i).card) * Fintype.card G / (m^k)^2
    ∃ bad : V → Finset G,
      (∀ v x, x ∈ bad v ↔ ∃ l : L, threeShiftLongDiskN7 (model v l.1) (radius v)
        (j v l.1 (threeShiftBettiReadN7 β place (m^k) (.inl v) l.1
          (threeShiftSlotProjN7 slot l.1 (perm v x)) - a (.inl v) l))) ∧
      (∀ v, (bad v).card ≤ c) ∧
      (Fintype.card (JetIndex d J) * c) * r^31 ≤ fee * Fintype.card (JetIndex d J × G) := by
  intro G L a c
  let read := fun (v : V) (l : L) => threeShiftBettiReadN7 β place (m^k) (.inl v) l.1
  let pair := fun p : ZMod (m^k) × ZMod (m^k) => (![p.1,p.2] : Fin 2 → ZMod (m^k))
  let hit := fun (v : V) (l : L) p => threeShiftLongDiskN7 (model v l.1) (radius v)
    (j v l.1 (read v l (pair p) - a (.inl v) l))
  have unique : ∀ v l p q, hit v l p → hit v l q → p = q := by
    intro v l p q h₁ h₂
    have kill : (m^k) • (pair p - pair q) = 0 := by
      funext i
      change (m^k) • ((pair p - pair q) i) = (0 : ZMod (m^k))
      rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _), zero_mul]
    have eq : read v l (pair p) = read v l (pair q) := by
      suffices h : read v l (pair p) - a (.inl v) l = read v l (pair q) - a (.inl v) l from sub_left_inj.mp h
      apply hj v l.1
      obtain ⟨b₁,b₂,b₃,b₄,b₆⟩ := integral v l.1
      refine threeShiftLongSepN7 (model v l.1) b₁ b₂ b₃ b₄ b₆ (hr v) (m^k) (hs v)
        _ _ h₁ h₂ ?_
      rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub, ← map_nsmul, ← map_nsmul,
        kill, map_zero, map_zero]
    have ep : pair p = pair q := threeShiftBettiReadInjN7 β place (m^k) hp (.inl v) l.1 eq
    exact Prod.ext (congrFun ep 0) (congrFun ep 1)
  have card : Fintype.card L = ∑ i, (D i).card := threeShiftPoleCardN7 D
  obtain ⟨bad,mem,count,budget⟩ := threeGridZeroPatchUnionN7 J (fun l : L => slot l.1)
    perm hit unique (r:=r) (fee:=fee) (by rwa [card])
  rw [card] at count budget
  refine ⟨bad, ?_, count, budget⟩
  intro v x
  rw [mem]
  apply exists_congr
  intro l
  have proj : pair ((perm v x).toAdd (slot l.1 0), (perm v x).toAdd (slot l.1 1)) =
      threeShiftSlotProjN7 slot l.1 (perm v x) := by
    funext i
    fin_cases i <;> rfl
  unfold hit
  rw [proj] <;> rfl

#print axioms threeGridZeroHitUnionN7
end Q484.Crystal.NeroFirstCopy
