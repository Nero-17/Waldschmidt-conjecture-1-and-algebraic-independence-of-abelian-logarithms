import Q484.MixedSlots.ThreeShiftFiniteBallN7
import Q484.MixedSlots.ThreeShiftFiniteQuadN7
import Q484.MixedSlots.ThreeShiftFiniteSepN7

namespace Q484.MixedSlots

theorem threeShiftFiniteChartSepN7 {G B V L : Type} [AddCommGroup G]
    {E : B → Type} [∀ b, AddCommGroup (E b)]
    {K : V → Type} [∀ v, NormedField (K v)] [∀ v, IsUltrametricDist (K v)]
    (π : ∀ b, G →+ E b) (proj : L → B) (N : ℕ)
    (hit : V → L → G → Prop) (center : ∀ v : V, ∀ l : L, E (proj l))
    (U : ∀ v : V, ∀ b : B, Set (E b))
    (T : ∀ v : V, ∀ b : B, E b → K v)
    (F : ∀ v : V, B → PowerSeries (K v))
    (hne : ∀ v, (N : K v) ≠ 0) (hN : ∀ v, ‖(N : K v)‖ ≤ 1)
    (zero : ∀ v b, (0 : E b) ∈ U v b) (origin : ∀ v b, T v b 0 = 0)
    (faith : ∀ v b x, x ∈ U v b → T v b x = 0 → x = 0)
    (difference : ∀ v b x y, x ∈ U v b → y ∈ U v b →
      ‖T v b x‖ < 1 → ‖T v b y‖ < 1 →
      x - y ∈ U v b ∧ ‖T v b (x - y) - (T v b x - T v b y)‖ ≤
        (max ‖T v b x‖ ‖T v b y‖)^2)
    (hzero : ∀ v b, PowerSeries.coeff 0 (F v b) = 0)
    (hlinear : ∀ v b, PowerSeries.coeff 1 (F v b) = (N : K v))
    (hint : ∀ v b (n : ℕ), 2 ≤ n → ‖PowerSeries.coeff n (F v b)‖ ≤ 1)
    (eval : ∀ v b x, x ∈ U v b → ‖T v b x‖ < ‖(N : K v)‖ →
      HasSum (fun n : ℕ => PowerSeries.coeff n (F v b) * T v b x ^ n)
        (T v b (N • x)))
    (inside : ∀ v l y, hit v l y →
      π (proj l) y - center v l ∈ U v (proj l) ∧
      ‖T v (proj l) (π (proj l) y - center v l)‖ < ‖(N : K v)‖) :
    ∀ v l y z, hit v l y → hit v l z →
      N • (π (proj l) y - π (proj l) z) = 0 → π (proj l) y = π (proj l) z := by
  choose ball mem using fun (v : V) (b : B) =>
    threeShiftFiniteBallN7 (U v b) (T v b) N (zero v b) (origin v b)
      (hne v) (hN v) (fun a c => by
        rw [sub_eq_add_neg]
        simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max a (-c))
      (difference v b)
  refine threeShiftFiniteSepN7 (K := K) π proj N hit (fun v l => ball v (proj l))
    center (fun v l y h => (mem v (proj l) _).mpr (inside v l y h))
    (fun v l => T v (proj l)) (fun v l => origin v (proj l)) ?_ ?_ ?_
  · intro v l x hx
    exact faith v (proj l) x ((mem v (proj l) x).mp hx).1
  · intro v l x hx
    exact ((mem v (proj l) x).mp hx).2
  · intro v l x hx
    obtain ⟨hu, hs⟩ := (mem v (proj l) x).mp hx
    exact threeShiftFiniteQuadN7 N (F v (proj l)) _ _ (hzero v (proj l))
      (hlinear v (proj l)) (hint v (proj l)) (hs.le.trans (hN v))
      (eval v (proj l) x hu hs)

#print axioms threeShiftFiniteChartSepN7
end Q484.MixedSlots
