import Q484.HeightComplex.PrincipalApprox

noncomputable section
namespace Q484.Height.FW

structure Periods where
  a : ℂ
  b : ℂ
  independent : ∀ x y : ℝ, x * a + y * b = 0 → x = 0 ∧ y = 0

def period (P : Periods) (k : ℤ × ℤ) : ℂ := k.1 * P.a + k.2 * P.b

def wp (P : Periods) (z : ℂ) : ℂ :=
  1 / z^2 + ∑' k : ℤ × ℤ, if k = 0 then 0 else
    1 / (z - period P k)^2 - 1 / (period P k)^2

def zeta (P : Periods) (z : ℂ) : ℂ :=
  1 / z + ∑' k : ℤ × ℤ, if k = 0 then 0 else
    1 / (z - period P k) + 1 / period P k + z / (period P k)^2

def away (P : Periods) (S : Finset ℂ) (r : ℝ) (z : ℂ) : Prop :=
  ∀ u ∈ S, ∀ k : ℤ × ℤ, r ≤ ‖z - u - period P k‖

structure Hyp (P : Periods) (S : Finset ℂ) (L : ℂ → ℂ) (r B : ℝ) : Prop where
  origin : 0 ∈ S
  small : 0 < r ∧ r ≤ 1
  disjoint : ∀ u ∈ S, ∀ v ∈ S, ∀ k : ℤ × ℤ,
    u ≠ v ∨ k ≠ 0 → 2*r < ‖u - v - period P k‖
  periodic : ∀ k z, (∀ u ∈ S, ∀ j, z - u ≠ period P j) → L (z + period P k) = L z
  regular : ∀ z, (∀ u ∈ S, ∀ k, z - u ≠ period P k) → AnalyticAt ℂ L z
  bound : ∀ z, away P S r z → ‖L z‖ ≤ B

abbrev Index := Option (ℂ × ℕ)

def terms (S : Finset ℂ) (M : ℕ) : Finset Index := by
  classical
  exact insert none (((S ×ˢ Finset.range M).erase (0,0)).image some)

def order : Index → ℕ
  | none => 0
  | some (_, j) => j - 1

def seed (P : Periods) : Index → ℂ → ℂ
  | none => fun _ => 1
  | some (u, 0) => fun z => zeta P (z-u) - zeta P z + zeta P u
  | some (u, _+1) => fun z => wp P (z-u)

def normalized (c : Index → ℂ) (i : Index) : ℂ :=
  c i * (-1 : ℂ)^(order i) / (((order i)+1).factorial : ℂ)

/-- The one-variable argument of Fan–Wan, proof of Lemma 4.1, p.21,
isolated as an external hypothesis. K and the cutoff depend only on
the lattice and the marked points. The index (u,j) denotes pole order j+1. -/
def OneVariable (P : Periods) (S : Finset ℂ) : Prop :=
  ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ ∀ (L : ℂ → ℂ) (r B : ℝ),
    Hyp P S L r B → r ≤ r₀ → 1 ≤ B → ∀ M : ℕ, 1 ≤ M →
    ∃ c : Index → ℂ, ‖c none‖ ≤ K * B ∧
      (∀ u j, some (u,j) ∈ terms S M → ‖c (some (u,j))‖ ≤ B * r^(j+1)) ∧
      ∀ z, away P S (4*r) z →
        ‖(∑ i ∈ terms S M, normalized c i *
          ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[order i]) (seed P i) z) - L z‖ ≤
          K * B * (1/2)^M

theorem toLaurent {P : Periods} {S : Finset ℂ} (fw : OneVariable P S) :
    ∃ K r₀ : ℝ, 1 ≤ K ∧ 0 < r₀ ∧ ∀ (L : ℂ → ℂ) (r B : ℝ),
    Hyp P S L r B → r ≤ r₀ → 1 ≤ B → ∀ M : ℕ, 1 ≤ M →
    ∀ (T : Type) (z : T → ℂ), (∀ x, away P S (4*r) (z x)) →
    ∀ d : (T → ℂ) → T → ℂ,
    (∀ i ∈ terms S M, ∀ x,
      (d^[order i]) (fun y => seed P i (z y)) x =
      ((deriv : (ℂ → ℂ) → ℂ → ℂ)^[order i]) (seed P i) (z x)) →
    ∃ c : Index → ℂ, LaurentEstimate (fun x => L (z x)) d
      (fun i x => seed P i (z x)) (terms S M) order (normalized c) M (K * B) := by
  classical
  obtain ⟨K, r₀, hk, hr, h⟩ := fw
  refine ⟨K, r₀, hk, hr, ?_⟩
  intro L r B hL hsmall hb M hm T z hz d hd
  obtain ⟨c, hc, hu, he⟩ := h L r B hL hsmall hb M hm
  refine ⟨c, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | none => exact Nat.zero_le _
    | some p =>
      obtain ⟨u,j⟩ := p
      have hj : j < M := by
        simp [terms] at hi
        grind
      simp only [order]
      omega
  · intro i hi
    refine (laurent_signed_coeff (c i) (order i)).trans ?_
    cases i with
    | none => exact hc
    | some p =>
      obtain ⟨u,j⟩ := p
      refine (hu u j hi).trans ?_
      have hb' : 0 ≤ B := by linarith
      exact (mul_le_of_le_one_right hb'
        (pow_le_one₀ hL.small.1.le hL.small.2)).trans (le_mul_of_one_le_left hb' hk)
  · intro x
    have e := he (z x) (hz x)
    rw [Finset.sum_congr rfl (fun i hi =>
      congrArg (fun w => normalized c i * w) (hd i hi x))]
    exact e

end Q484.Height.FW
