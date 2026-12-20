import Q484.MixedSlots.ThreeShiftLongSepN7
import Q484.MixedSlots.ThreeShiftBettiReadN7
import Q484.Crystal.ExceptionNeroRealizationSourceLocalSelected
import Q484.MixedSlots.ThreeShiftBothHitN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal
open Q484.Crystal.NeroFirstCopy
open scoped Classical
attribute [local instance] jetAdditive
theorem threeShiftLongHitN7 {m k d c : ℕ} {r b : ℝ} [NeZero (m^k)]
    (h : sourceLocalAt m k d c r b)
    {B V W : Type} [Nonempty B]
    (slot : B → Fin 2 ↪ Fin d) {C u H : ℝ}
    {L : Type} [Fintype L] (hc : Fintype.card L ≤ c)
    (proj : L → B)
    {E : V ⊕ W → L → Type} [∀ v l, AddCommGroup (E v l)]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : L → WeierstrassCurve.Affine K} (β : ∀ l, CurveBetti (curve l) Ω)
    (place : ∀ v l, WeierstrassCurve.Affine.Point ((curve l).baseChange Ω) →+ E v l)
    (hp : ∀ v l, Function.Injective (place v l))
    (a : ∀ v l, E v l)
    {M : V → Type} [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)]
    [∀ v, CharZero (M v)] [∀ v, DecidableEq (M v)]
    (D : ∀ v, L → WeierstrassCurve.Affine (M v))
    (j : ∀ v l, E (.inl v) l →+ (D v l).Point)
    (hj : ∀ v l, Function.Injective (j v l))
    (integral : ∀ v l, ‖(D v l).a₁‖ ≤ 1 ∧ ‖(D v l).a₂‖ ≤ 1 ∧ ‖(D v l).a₃‖ ≤ 1 ∧
      ‖(D v l).a₄‖ ≤ 1 ∧ ‖(D v l).a₆‖ ≤ 1)
    (radius : V → ℝ) (hr : ∀ v, 0 ≤ radius v)
    (hs : ∀ v, radius v < ‖((m^k:ℕ):M v)‖)
    (q : ∀ w : W, ∀ l, ℂ →+ E (.inr w) l)
    (disc : ∀ w l, DiscreteTopology (q w l).ker)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u)
    (hH : H ≤ (m:ℝ)*r^C) :
    ∃ δ : W → L → ℝ, (∀ w l, 0 < δ w l) ∧
      ∃ hit : ∀ v l, E v l → Prop,
        (∀ v l y, hit (.inl v) l y ↔ threeShiftLongDiskN7 (D v l) (radius v) (j v l (y - a (.inl v) l))) ∧
        (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l u = y - a (.inr w) l ∧
          ‖u‖ ≤ δ w l / (3 * (m^k : ℕ))) ∧
    let excluded := fun v => Finset.univ.filter fun y : (Multiplicative (Fin d → ZMod (m^k))) =>
      ∃ l, hit v l (threeShiftBettiReadN7 β place (m^k) v l (threeShiftSlotProjN7 slot (proj l) y))
    let exc := fun v : V => excluded (.inl v)
    let bad := fun w : W => excluded (.inr w)
    let Z := (m:ℝ)*r^u/4
    let p := ⌈r^31⌉₊
    ∃ sample : Finset (Multiplicative (Fin d → ZMod (m^k))), sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  let finite := fun v l (y : E (.inl v) l) => threeShiftLongDiskN7 (D v l) (radius v) (j v l (y - a (.inl v) l))
  have hf : ∀ v l y z, finite v l y → finite v l z → (m^k) • (y-z) = 0 → y = z := by
    intro v l y z hy hz kill
    obtain ⟨h₁,h₂,h₃,h₄,h₆⟩ := integral v l
    suffices y - a (.inl v) l = z - a (.inl v) l by simpa using congrArg (fun x => x + a (.inl v) l) this
    apply hj v l
    refine threeShiftLongSepN7 (D v l) h₁ h₂ h₃ h₄ h₆ (hr v) (m^k) (hs v) _ _ hy hz ?_
    rw [← map_sub, sub_sub_sub_cancel_right, ← map_nsmul, kill, map_zero]
  obtain ⟨δ,hδ,hit,hf₀,ha,sep⟩ := threeShiftBothHitN7 (Nat.pos_of_ne_zero (NeZero.ne (m^k))) a finite hf q disc
  refine ⟨δ,hδ,hit,hf₀,ha,?_⟩
  exact h slot hc proj (threeShiftBettiReadN7 β place (m^k)) (threeShiftBettiReadInjN7 β place (m^k) hp) hit sep hC hu hH
#print axioms threeShiftLongHitN7
end Q484.MixedSlots
