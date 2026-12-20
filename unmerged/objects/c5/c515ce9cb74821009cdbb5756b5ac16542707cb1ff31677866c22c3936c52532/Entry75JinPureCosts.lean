import Q484.Katz.Entry77RowCut
import Q484.MixedFull.JetRowCosts
namespace Q484.HeightGrid
open Q484.Local Q484.Mixed Q484.Katz NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 2400000
variable {F I S Atom Term : Type} [Field F] [NumberField F] {d J : ℕ}

def jinPureBounds (support : S → (Fin d → ℕ) → Finset Term)
    (coeff : S → (Fin d → ℕ) → Term → F)
    (words : S → (Fin d → ℕ) → Term → List Atom) (x : Atom → F)
    (J : ℕ) (v : F → ℝ) (B : ℝ) (arch : Bool) : Prop :=
  ∃ (r : ℕ) (M H : ℝ), 1 ≤ M ∧ 0 ≤ H ∧ (∀ w, v (x w) ≤ M) ∧
    ∀ u k, (∑ j, k j) ≤ J →
      (∀ t ∈ support u k, v (coeff u k t) ≤ H ∧ (words u k t).length ≤ r) ∧
      (if arch then ((support u k).card:ℝ) else 1) * (H * M^r) ≤ B

private theorem jinPureBound {support : S → (Fin d → ℕ) → Finset Term}
    {coeff : S → (Fin d → ℕ) → Term → F}
    {words : S → (Fin d → ℕ) → Term → List Atom} {x : Atom → F}
    {v : F → ℝ} {B : ℝ} {arch : Bool}
    (h : jinPureBounds support coeff words x J v B arch)
    (one : v 1 = 1) (mul : ∀ a b, v (a*b) = v a * v b) (pos : ∀ a, 0 ≤ v a)
    (sum : ∀ (s : Finset Term) (g : Term → F) (b : ℝ), 0 ≤ b → (∀ t ∈ s, v (g t) ≤ b) →
      v (∑ t ∈ s, g t) ≤ (if arch then (s.card:ℝ) else 1) * b)
    (u : S) (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    v (entry77Expand (support u k) (coeff u k) (words u k) x) ≤ B := by
  obtain ⟨r,M,H,hm,hh,hx,hc⟩ := h
  obtain ⟨ht,hb⟩ := hc u k hk
  have hm' := zero_le_one.trans hm
  have hw (l : List Atom) : v (l.map x).prod ≤ M^l.length := by
    induction l with
    | nil => simp [one]
    | cons w l ih =>
      rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ',mul]
      exact mul_le_mul (hx w) ih (pos _) hm'
  refine le_trans (sum _ _ _ (mul_nonneg hh (pow_nonneg hm' r)) ?_) hb
  intro t h
  rw [mul]
  exact mul_le_mul (ht t h).1 ((hw _).trans (pow_le_pow_right₀ hm (ht t h).2)) (pos _) hh

theorem jinFiniteBound {support : S → (Fin d → ℕ) → Finset Term}
    {coeff : S → (Fin d → ℕ) → Term → F}
    {words : S → (Fin d → ℕ) → Term → List Atom} {x : Atom → F}
    (v : FinitePlace F) {B : ℝ}
    (h : jinPureBounds support coeff words x J v B false)
    (u : S) (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    v (entry77Expand (support u k) (coeff u k) (words u k) x) ≤ B := by
  refine jinPureBound h (map_one v) (map_mul v) (fun _ => apply_nonneg v _) ?_ u k hk
  intro s g b hb hs
  simp only [Bool.false_eq_true, if_false, one_mul]
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht]
    exact (map_add_le_max v _ _).trans (max_le (hs t (by simp))
      (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))

theorem jinInfiniteBound {support : S → (Fin d → ℕ) → Finset Term}
    {coeff : S → (Fin d → ℕ) → Term → F}
    {words : S → (Fin d → ℕ) → Term → List Atom} {x : Atom → F}
    (v : InfinitePlace F) {B : ℝ}
    (h : jinPureBounds support coeff words x J (fun z => ‖v.embedding z‖) B true)
    (u : S) (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    ‖v.embedding (entry77Expand (support u k) (coeff u k) (words u k) x)‖ ≤ B := by
  refine jinPureBound h (by simp) (by intros; simp [norm_mul]) (fun _ => norm_nonneg _) ?_ u k hk
  intro s g b _ hs
  simp only [map_sum, if_true]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hs).trans (by simp))

end Q484.HeightGrid
