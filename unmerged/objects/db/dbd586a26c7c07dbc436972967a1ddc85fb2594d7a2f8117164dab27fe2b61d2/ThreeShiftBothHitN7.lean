import Q484.MixedSlots.ThreeShiftFiniteLocalHitN7
import Q484.MixedSlots.ThreeShiftComplexSepN7
namespace Q484.MixedSlots
theorem threeShiftBallHitN7 {E K : Type} [AddCommGroup E]
    [NormedField K] [IsUltrametricDist K]
    (N : ℕ) (center : E) (U : Set E) (T : E → K)
    (F : PowerSeries K) (hne : (N : K) ≠ 0) (hN : ‖(N : K)‖ ≤ 1)
    (zero : (0 : E) ∈ U) (origin : T 0 = 0)
    (faith : ∀ x ∈ U, T x = 0 → x = 0)
    (difference : ∀ x y, x ∈ U → y ∈ U → ‖T x‖ < 1 → ‖T y‖ < 1 →
      x - y ∈ U ∧ ‖T (x - y) - (T x - T y)‖ ≤ (max ‖T x‖ ‖T y‖)^2)
    (hzero : PowerSeries.coeff 0 F = 0)
    (hlinear : PowerSeries.coeff 1 F = (N : K))
    (hint : ∀ n : ℕ, 2 ≤ n → ‖PowerSeries.coeff n F‖ ≤ 1)
    (eval : ∀ x ∈ U, ‖T x‖ < ‖(N : K)‖ →
      HasSum (fun n : ℕ => PowerSeries.coeff n F * T x ^ n) (T (N • x)))
    :
    ∀ y z, (y - center ∈ U ∧ ‖T (y - center)‖ < ‖(N : K)‖) →
      (z - center ∈ U ∧ ‖T (z - center)‖ < ‖(N : K)‖) → N • (y-z) = 0 → y = z :=
  threeShiftFiniteLocalHitN7 N _ center U T F hne hN zero origin faith difference
    hzero hlinear hint eval (fun _ h => h)

theorem threeShiftBothHitN7 {V W L : Type} {N : ℕ} (hn : 0 < N)
    {E : V ⊕ W → L → Type} [∀ v l, AddCommGroup (E v l)]
    (a : ∀ v l, E v l)
    (finite : ∀ v : V, ∀ l, E (.inl v) l → Prop)
    (hf : ∀ v l y z, finite v l y → finite v l z → N • (y-z) = 0 → y = z)
    (q : ∀ w : W, ∀ l, ℂ →+ E (.inr w) l)
    (disc : ∀ w l, DiscreteTopology (q w l).ker) :
    ∃ δ : W → L → ℝ, (∀ w l, 0 < δ w l) ∧
      ∃ hit : ∀ v l, E v l → Prop,
        (∀ v l y, hit (.inl v) l y ↔ finite v l y) ∧
        (∀ w l y, hit (.inr w) l y ↔ ∃ u : ℂ, q w l u = y - a (.inr w) l ∧
          ‖u‖ ≤ δ w l / (3 * N)) ∧
        ∀ v l y z, hit v l y → hit v l z → N • (y-z) = 0 → y = z := by
  choose δ hδ gap using fun w l => @threeShiftComplexGapN7 (q w l).ker (disc w l)
  let hit : ∀ v l, E v l → Prop
    | .inl v => finite v
    | .inr w => fun l y => ∃ u : ℂ, q w l u = y - a (.inr w) l ∧ ‖u‖ ≤ δ w l / (3 * N)
  refine ⟨δ,hδ,hit,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl,?_⟩
  intro v l y z hy hz h
  cases v with
  | inl v => exact hf v l y z hy hz h
  | inr w => exact threeShiftComplexSepN7 (q w l) (hδ w l) (gap w l) hn
      (a := a (.inr w) l) hy hz h
#print axioms threeShiftBallHitN7
#print axioms threeShiftBothHitN7
end Q484.MixedSlots
