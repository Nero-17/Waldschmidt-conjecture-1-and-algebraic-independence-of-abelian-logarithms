import JADNSevenRadius

namespace Q484.AddGauss
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem jaeNSeven_vector_series {m n : ℕ}
    (a : Fin n → (Fin m → ℕ) → K) (f : (Fin m → K) → Fin n → K)
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 < r)
    (ha : ∀ j k, ‖a j k‖ * r ^ (∑ i, k i) ≤ B)
    (hs : ∀ j z, ‖z‖ ≤ r →
      HasSum (fun k : {k : Fin m → ℕ // 2 ≤ ∑ i, k i} =>
        a j k.val * ∏ i, z i ^ k.val i) (f z j))
    (x y : Fin m → K) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖f x - f y‖ ≤ B / r ^ 2 * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  have hn := (norm_nonneg x).trans (le_max_left ‖x‖ ‖y‖)
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg hB (sq_nonneg r)) hn)
      (norm_nonneg (x - y)))).2
  intro j
  exact jadNSeven_series (a j) (fun z => f z j) B r hB hr
    (ha j) (hs j) x y hx hy

theorem jaeNSeven_group_series {m n : ℕ}
    (pack : ((Fin n → K) × (Fin n → K)) →ₗᵢ[K] (Fin m → K))
    (F : (Fin n → K) → (Fin n → K) → Fin n → K)
    (a : Fin n → (Fin m → ℕ) → K)
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 < r)
    (ha : ∀ j k, ‖a j k‖ * r ^ (∑ i, k i) ≤ B)
    (hs : ∀ j u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
      HasSum (fun k : {k : Fin m → ℕ // 2 ≤ ∑ i, k i} =>
        a j k.val * ∏ i, pack (u,v) i ^ k.val i) ((F u v - (u + v)) j))
    (u v x y : Fin n → K) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r)
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖(F u x - (u + x)) - (F v y - (v + y))‖ ≤
      B / r ^ 2 * max (max ‖u‖ ‖x‖) (max ‖v‖ ‖y‖) * max ‖u - v‖ ‖x - y‖ := by
  have hux : ‖pack (u,x)‖ ≤ r := (pack.norm_map _).le.trans (max_le hu hx)
  have hvy : ‖pack (v,y)‖ ≤ r := (pack.norm_map _).le.trans (max_le hv hy)
  have hn := (norm_nonneg u).trans ((le_max_left ‖u‖ ‖x‖).trans
    (le_max_left _ (max ‖v‖ ‖y‖)))
  have hdiff : 0 ≤ max ‖u - v‖ ‖x - y‖ :=
    (norm_nonneg _).trans (le_max_left _ _)
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (div_nonneg hB (sq_nonneg r)) hn) hdiff)).2
  intro j
  let g := fun (z : Fin m → K) =>
    ∑' k : {k : Fin m → ℕ // 2 ≤ ∑ i, k i}, a j k.val * ∏ i, z i ^ k.val i
  have pair (k : {k : Fin m → ℕ // 2 ≤ ∑ i, k i}) :=
    jadNSeven_monomial k.val (a j k.val) (pack (u,x)) (pack (v,y)) B r hr
      hux hvy k.property (ha j k.val)
  have bound := jacNSeven_limit (l := Filter.atTop)
    (fun (s : Finset {k : Fin m → ℕ // 2 ≤ ∑ i, k i}) (z : Fin m → K) =>
      ∑ k ∈ s, a j k.val * ∏ i, z i ^ k.val i) g (pack (u,x)) (pack (v,y))
    (B / r ^ 2 * max ‖pack (u,x)‖ ‖pack (v,y)‖ * ‖pack (u,x) - pack (v,y)‖)
    (hs j u x hu hx).summable.hasSum (hs j v y hv hy).summable.hasSum
    (Filter.Eventually.of_forall fun s =>
      jacNSeven_finite
        (fun (k : {k : Fin m → ℕ // 2 ≤ ∑ i, k i}) (z : Fin m → K) =>
          a j k.val * ∏ i, z i ^ k.val i)
        s _ _ _ (mul_nonneg (mul_nonneg (div_nonneg hB (sq_nonneg r))
          ((norm_nonneg _).trans (le_max_left _ _))) (norm_nonneg _))
        (fun k _ => pair k))
  unfold g at bound
  rw [(hs j u x hu hx).tsum_eq, (hs j v y hv hy).tsum_eq,
    ← map_sub, pack.norm_map, pack.norm_map, pack.norm_map] at bound
  exact bound

end Q484.AddGauss
