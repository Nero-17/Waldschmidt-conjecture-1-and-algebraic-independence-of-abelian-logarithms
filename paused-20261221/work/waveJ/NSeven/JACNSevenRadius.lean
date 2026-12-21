import Mathlib
open Filter Topology
namespace Q484.AddGauss
variable {V E : Type*} [NormedAddCommGroup V] [NormedAddCommGroup E] [IsUltrametricDist E]

theorem jacNSeven_finite {ι : Type*} (a : ι → V → E)
    (s : Finset ι) (x y : V) (D : ℝ) (hD : 0 ≤ D)
    (h : ∀ i ∈ s, ‖a i x - a i y‖ ≤ D) :
    ‖(∑ i ∈ s, a i x) - ∑ i ∈ s, a i y‖ ≤ D := by
  classical
  rw [← Finset.sum_sub_distrib]
  induction s using Finset.induction_on with
  | empty => simpa using hD
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem jacNSeven_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (a : ι → V → E) (f : V → E) (x y : V) (D : ℝ)
    (hx : Tendsto (fun i => a i x) l (𝓝 (f x)))
    (hy : Tendsto (fun i => a i y) l (𝓝 (f y)))
    (h : ∀ᶠ i in l, ‖a i x - a i y‖ ≤ D) :
    ‖f x - f y‖ ≤ D := by
  exact le_of_tendsto (hx.sub hy).norm h

theorem jacNSeven_local_series {ι : Type*}
    (a : ι → V → E) (f : V → E) (C r : ℝ) (hC : 0 ≤ C)
    (hs : ∀ z, ‖z‖ ≤ r → HasSum (fun m => a m z) (f z))
    (ha : ∀ m x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
      ‖a m x - a m y‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖)
    (x y : V) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖f x - f y‖ ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  classical
  have hD : 0 ≤ C * max ‖x‖ ‖y‖ * ‖x - y‖ :=
    mul_nonneg (mul_nonneg hC ((norm_nonneg x).trans (le_max_left _ _))) (norm_nonneg _)
  refine jacNSeven_limit (l := atTop)
    (fun s : Finset ι => fun z => ∑ m ∈ s, a m z)
    f x y _ (hs x hx) (hs y hy) ?_
  exact Eventually.of_forall fun s =>
    jacNSeven_finite a s x y _ hD fun m _ => ha m x y hx hy

end Q484.AddGauss
