import Q484.MixedSlots.ThreeShiftLongDenN7
import Q484.MixedSlots.ThreeShiftLongChosenN7
import Q484.MixedSlots.ThreeShiftLongSepN7
import Q484.MixedSlots.ThreeShiftPoleSampleN7
import Q484.MixedSlots.ThreeShiftBettiHitN7
import Q484.MixedSlots.ThreeShiftPoleLabelsN7
namespace Q484.MixedSlots
open Q484.Height Q484.JointCrystal Q484.Crystal.NeroFirstCopy
open scoped Classical
attribute [local instance] jetAdditive

theorem threeShiftDenChosenN7 {m k d : ℕ} {r b : ℝ} [NeZero (m^k)]
    {B V W : Type} [Nonempty B] [Fintype B]
    {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {curve : B → WeierstrassCurve.Affine K} (β : ∀ i, CurveBetti (curve i) Ω)
    (D : ∀ i, Finset (WeierstrassCurve.Affine.Point ((curve i).baseChange Ω)))
    (h : sourceLocalAt m k d (∑ i, (D i).card) r b)
    (slot : B → Fin 2 ↪ Fin d) {C u H : ℝ}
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
    (q : ∀ w : W, ∀ i, ℂ →+ E (.inr w) i)
    (δ : ℝ) (sepArch : ∀ w l, ∀ a y z : E (.inr w) l,
      (∃ u : ℂ, q w l u = y-a ∧ ‖u‖ ≤ δ/(3*(m^k : ℕ))) →
      (∃ u : ℂ, q w l u = z-a ∧ ‖u‖ ≤ δ/(3*(m^k : ℕ))) →
      (m^k) • (y-z) = 0 → y = z)
    (hC : 0 ≤ C) (hu : C + 193 ≤ u)
    (hH : H ≤ (m:ℝ)*r^C) :
    let c := ∑ i, (D i).card
    let L := threeShiftPoleLabelsN7 D
    let a := threeShiftPoleCenterN7 D place base
    let P := fun (v : V) (l : L) (g : Multiplicative (Fin d → ZMod (m^k))) =>
      j v l.1 (threeShiftBettiReadN7 β place (m^k) (.inl v) l.1
        (threeShiftSlotProjN7 slot l.1 g) - a (.inl v) l)
    ∃ radius : V → ℝ, (∀ v, ‖((m^k:ℕ):M v)‖/2 ≤ radius v ∧ radius v < ‖((m^k:ℕ):M v)‖) ∧

      ∃ hit : ∀ v, ∀ l : L, E v l.1 → Prop,
        (∀ v l y, hit (.inl v) l y ↔ threeShiftLongDiskN7 (model v l.1) (radius v) (j v l.1 (y - a (.inl v) l))) ∧
        (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l.1 u = y - a (.inr w) l ∧
          ‖u‖ ≤ δ / (3 * (m^k : ℕ))) ∧
    let excluded := fun v => Finset.univ.filter fun y : (Multiplicative (Fin d → ZMod (m^k))) =>
      ∃ l, hit v l (threeShiftBettiReadN7 β place (m^k) v l.1 (threeShiftSlotProjN7 slot l.1 y))
    let exc := fun v : V => excluded (.inl v)
    let bad := fun w : W => excluded (.inr w)
    let Z := (m:ℝ)*r^u/4
    let p := ⌈r^31⌉₊
    (∀ v g, g ∉ exc v → ∀ l : L, P v l g ≠ 0 ∧
      ‖((m^k:ℕ):M v)^2 * Q484.Crystal.affineCoords (model v l.1) (P v l g) false‖ ≤ 1 ∧
      ‖((m^k:ℕ):M v)^3 * Q484.Crystal.affineCoords (model v l.1) (P v l g) true‖ ≤ 1) ∧
    ∃ sample : Finset (Multiplicative (Fin d → ZMod (m^k))), sample.card = p^2 ∧
      (1 ≤ Z ∧ b + sample.card * H ≤ (Z-1)*Real.log 2 ∧
        1 + c * (((sample.card:ℝ)+1)^c * (((sample.card:ℝ)+1)^c + 1)) ≤ (2:ℝ)^Z ∧
        Real.log ((sample.card.factorial:ℝ)^c) / Real.log 2 ≤ Z) ∧
      sample.Nonempty ∧ p^2 ≤ sample.card ∧ r^31 ≤ (p:ℝ) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l x, (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  intro c L a P
  have hn (v : V) : 0 < ‖((m^k:ℕ):M v)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne (m^k)))
  have bound := fun v : V => threeShiftLongGridDenN7 (fun l : L => model v l.1)
    (fun l => integral v l.1) (m^k) (hn v) (P v)
  choose radius hr using bound
  have hr0 (v : V) : 0 ≤ radius v := (half_pos (hn v)).le.trans (hr v).1
  obtain ⟨hit,hf,ha,rest⟩ := threeShiftLongChosenN7 β D h slot place hp base
    model j hj integral radius hr0 (fun v => (hr v).2.1) q δ sepArch hC hu hH
  refine ⟨radius,fun v => ⟨(hr v).1,(hr v).2.1⟩,hit,hf,ha,?_⟩
  intro excluded exc bad Z p
  refine ⟨?_,rest⟩
  intro v g hg l
  apply (hr v).2.2 l g
  intro inside
  apply hg
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,(hf v l _).mpr inside⟩

#print axioms threeShiftDenChosenN7
end Q484.MixedSlots

