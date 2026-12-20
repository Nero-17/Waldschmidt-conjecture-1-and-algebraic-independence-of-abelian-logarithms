import Q484.MixedSlots.ThreeShiftBettiReadN7
import Q484.Crystal.ExceptionNeroRealizationSourceLocalSelected
import Q484.MixedSlots.ThreeShiftBothChosenN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal
open Q484.Crystal.NeroFirstCopy
open scoped Classical
attribute [local instance] jetAdditive
theorem threeShiftBettiChosenN7 {m k d c : ℕ} {r b : ℝ} [NeZero (m^k)]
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
    (finite : ∀ v : V, ∀ l, E (.inl v) l → Prop)
    (hf : ∀ v l y z, finite v l y → finite v l z → (m^k) • (y-z) = 0 → y = z)
    (q : ∀ w : W, ∀ l, ℂ →+ E (.inr w) l)
    (δ : ℝ)
    (sepArch : ∀ w l, ∀ a y z : E (.inr w) l,
      (∃ u : ℂ, q w l u = y-a ∧ ‖u‖ ≤ δ / (3 * (m^k : ℕ))) →
      (∃ u : ℂ, q w l u = z-a ∧ ‖u‖ ≤ δ / (3 * (m^k : ℕ))) →
      (m^k) • (y-z) = 0 → y = z)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u)
    (hH : H ≤ (m:ℝ)*r^C) :
      ∃ hit : ∀ v l, E v l → Prop,
        (∀ v l y, hit (.inl v) l y ↔ finite v l y) ∧
        (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l u = y - a (.inr w) l ∧
          ‖u‖ ≤ δ / (3 * (m^k : ℕ))) ∧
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
  obtain ⟨hit,hf₀,ha,sep⟩ := threeShiftBothChosenN7 (N:=m^k) a finite hf q δ sepArch
  refine ⟨hit,hf₀,ha,?_⟩
  exact h slot hc proj (threeShiftBettiReadN7 β place (m^k)) (threeShiftBettiReadInjN7 β place (m^k) hp) hit sep hC hu hH
#print axioms threeShiftBettiChosenN7
end Q484.MixedSlots

