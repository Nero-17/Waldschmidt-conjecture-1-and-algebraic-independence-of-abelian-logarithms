import JATowerMultiply

namespace Q484.HeightGrid
open scoped Classical

variable {K : Type} [NormedField K]

theorem towerQuadraticAddition
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (a : ℕ × ℕ → K) (h0 : a (0,0) = 0)
    (h1 : a (1,0) = 1) (h2 : a (0,1) = 1)
    (ha : ∀ i : ℕ × ℕ, 2 ≤ i.1 + i.2 → ‖a i‖ ≤ 1)
    (x y z : K) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hs : HasSum (fun i : ℕ × ℕ => a i * x ^ i.1 * y ^ i.2) z) :
    ‖z - (x+y)‖ ≤ (max ‖x‖ ‖y‖)^2 := by
  let f := fun i : ℕ × ℕ => a i * x ^ i.1 * y ^ i.2 -
    ((if i = (1,0) then x else 0) + (if i = (0,1) then y else 0))
  have sx : HasSum (fun i : ℕ × ℕ => if i = (1,0) then x else 0) x :=
    hasSum_ite_eq _ _
  have sy : HasSum (fun i : ℕ × ℕ => if i = (0,1) then y else 0) y :=
    hasSum_ite_eq _ _
  have ht : Filter.Tendsto (fun s : Finset (ℕ × ℕ) => ∑ i ∈ s, f i)
      Filter.atTop (nhds (z - (x+y))) := hs.sub (sx.add sy)
  apply le_of_tendsto ht.norm
  apply Filter.Eventually.of_forall
  intro s
  change ‖∑ i ∈ s, f i‖ ≤ (max ‖x‖ ‖y‖)^2
  induction s using Finset.induction_on with
  | empty => simpa using (sq_nonneg (max ‖x‖ ‖y‖))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (ultra _ _).trans (max_le ?_ ih)
    by_cases hd : 2 ≤ i.1 + i.2
    · have h10 : i ≠ (1,0) := by intro e; subst i; simp at hd
      have h01 : i ≠ (0,1) := by intro e; subst i; simp at hd
      simp only [f, if_neg h10, if_neg h01, zero_add, sub_zero,
        norm_mul, norm_pow, mul_assoc]
      have hm : 0 ≤ max ‖x‖ ‖y‖ := le_max_of_le_left (norm_nonneg x)
      calc
        _ ≤ ‖x‖ ^ i.1 * ‖y‖ ^ i.2 :=
          mul_le_of_le_one_left (by positivity) (ha i hd)
        _ ≤ (max ‖x‖ ‖y‖) ^ (i.1 + i.2) := by
          rw [pow_add]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
            (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
            (by positivity) (by positivity)
        _ ≤ _ := pow_le_pow_of_le_one hm (max_le hx hy) hd
    · obtain h | h | h : i = (0,0) ∨ i = (1,0) ∨ i = (0,1) := by
        rcases i with ⟨m,n⟩
        simp only [Prod.mk.injEq] at *
        omega
      all_goals
        subst i
        simpa [f, h0, h1, h2] using (sq_nonneg (max ‖x‖ ‖y‖))

theorem towerQuadraticMultiply {G : Type} [AddCommGroup G]
    (H : AddSubgroup G) (T : G → K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (origin : T 0 = 0) (unit : ∀ x ∈ H, ‖T x‖ ≤ 1)
    (a : ℕ × ℕ → K) (h0 : a (0,0) = 0)
    (h1 : a (1,0) = 1) (h2 : a (0,1) = 1)
    (ha : ∀ i : ℕ × ℕ, 2 ≤ i.1 + i.2 → ‖a i‖ ≤ 1)
    (hs : ∀ x ∈ H, ∀ y ∈ H,
      HasSum (fun i : ℕ × ℕ => a i * T x ^ i.1 * T y ^ i.2) (T (x+y)))
    (z : G) (hz : z ∈ H) (n : ℕ) :
    ‖T (n • z)‖ ≤ ‖T z‖ ∧ ‖T (n • z) - (n : K) * T z‖ ≤ ‖T z‖ ^ 2 :=
  towerMultiplyError H T ultra origin
    (fun x hx y hy => towerQuadraticAddition ultra a h0 h1 h2 ha _ _ _
      (unit x hx) (unit y hy) (hs x hx y hy)) z hz (unit z hz) n

#print axioms towerQuadraticMultiply
end Q484.HeightGrid
