import N28Unique

namespace Q484.N28

variable {K : Type*} [Field K] [CharZero K]

theorem legendreTaylor_exists {a : K} (ha : a ≠ 0) (hb : a ≠ 1) (u v : K) :
    ∃ y dy : ℕ → K, y 0 = u ∧ dy 0 = v ∧ LegendreTaylor a y dy := by
  let p : ℕ → K × K × K := Nat.rec (motive := fun _ => K × K × K)
    (u, v, u) (fun n q =>
      ((q.2.1 - 2 * (2 * a - 1) * n * q.1 -
          2 * ((n - 1 : ℕ) : K) * q.2.2) /
          (2 * a * (a - 1) * ((n : K) + 1)),
        -q.1 / (2 * ((n : K) + 1)), q.1))
  refine ⟨fun n => (p n).1, fun n => (p n).2.1, rfl, rfl, ?_⟩
  intro n
  have hp : (p n).2.2 = (p (n - 1)).1 := by cases n <;> rfl
  have hn : (n : K) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero n)
  have h₂ : (2 : K) ≠ 0 := by norm_num
  have hd := mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ ha) (sub_ne_zero.mpr hb)) hn
  have cancel (x d : K) (h : d ≠ 0) : d * (x / d) = x := by
    rw [mul_comm, div_mul_cancel₀ _ h]
  constructor
  · change 2 * a * (a - 1) * ((n : K) + 1) *
        (((p n).2.1 - 2 * (2 * a - 1) * n * (p n).1 -
          2 * ((n - 1 : ℕ) : K) * (p n).2.2) /
          (2 * a * (a - 1) * ((n : K) + 1))) +
        2 * (2 * a - 1) * n * (p n).1 +
        2 * ((n - 1 : ℕ) : K) * (p (n - 1)).1 = (p n).2.1
    rw [cancel _ _ hd, hp]
    ring
  · change 2 * ((n : K) + 1) * (-(p n).1 / (2 * ((n : K) + 1))) = -(p n).1
    exact cancel _ _ (mul_ne_zero h₂ hn)

theorem legendreTaylor_columns {a : K} (ha : a ≠ 0) (hb : a ≠ 1) (e : K) :
    ∃ f df g dg : ℕ → K, LegendreTaylor a f df ∧ LegendreTaylor a g dg ∧
      f 0 = 1 ∧ g 0 = 0 ∧ df 0 = e ∧ dg 0 = 1 := by
  obtain ⟨f, df, hf, hdf, ef⟩ := legendreTaylor_exists ha hb 1 e
  obtain ⟨g, dg, hg, hdg, eg⟩ := legendreTaylor_exists ha hb 0 1
  exact ⟨f, df, g, dg, ef, eg, hf, hg, hdf, hdg⟩

end Q484.N28
