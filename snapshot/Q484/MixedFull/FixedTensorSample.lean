import Mathlib

namespace Q484.Mixed
open NumberField MvPolynomial

variable {L ι Vars : Type} [Field L] [NumberField L]

private theorem fixedScalarClear (a : L) :
    ∃ n : ℕ, 0 < n ∧ ∀ c : ℕ, n ∣ c → ∀ (K : Type) [Field K] [Algebra L K],
      (c : K) * algebraMap L K a ∈ (integralClosure ℤ K).toSubring := by
  obtain ⟨n, hn, b, hb, _⟩ :=
    exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow a
  refine ⟨n, Nat.pos_of_ne_zero hn, ?_⟩
  rintro c ⟨r, rfl⟩ K _ _
  rw [Nat.mul_comm, Nat.cast_mul, mul_assoc, ← map_natCast (algebraMap L K) n,
    ← map_mul, hb]
  exact (integralClosure ℤ K).toSubring.mul_mem
    ((integralClosure ℤ K).natCast_mem r)
    (IsIntegral.map (algebraMap L K).toIntAlgHom (RingOfIntegers.isIntegral_coe b))

private theorem fixedPolynomialClear (f : MvPolynomial Vars L) :
    ∃ n : ℕ, 0 < n ∧ ∀ c : ℕ, n ∣ c → ∀ (K : Type) [Field K] [Algebra L K]
      (x : Vars → ℤ), (c : K) * eval (fun i => (x i : K))
        (MvPolynomial.map (algebraMap L K) f) ∈ (integralClosure ℤ K).toSubring := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨n, hn, ha⟩ := fixedScalarClear a
    refine ⟨n, hn, ?_⟩
    intro c hc K _ _ x
    rw [map_C, eval_C]
    exact ha c hc K
  | add f g hf hg =>
    obtain ⟨n, hn, hf⟩ := hf
    obtain ⟨m, hm, hg⟩ := hg
    refine ⟨n*m, Nat.mul_pos hn hm, ?_⟩
    intro c hc K _ _ x
    rw [map_add, map_add, mul_add]
    exact (integralClosure ℤ K).toSubring.add_mem
      (hf c (dvd_trans (dvd_mul_right n m) hc) K x)
      (hg c (dvd_trans (dvd_mul_left m n) hc) K x)
  | mul_X f i hf =>
    obtain ⟨n, hn, hf⟩ := hf
    refine ⟨n, hn, ?_⟩
    intro c hc K _ _ x
    rw [map_mul, map_mul, map_X, eval_X, ← mul_assoc]
    exact (integralClosure ℤ K).toSubring.mul_mem (hf c hc K x)
      ((integralClosure ℤ K).algebraMap_mem (x i))

/-- One denominator and degree bound for the fixed tensor and all its integer samples. -/
theorem fixedTensorSample [Fintype ι] [DecidableEq Vars]
    (tensor : ι → MvPolynomial Vars L) (h₀ : ι → L) :
    ∃ c₀ deg : ℕ, 0 < c₀ ∧ ∀ (K : Type) [Field K] [Algebra L K],
      (∀ j, (c₀:K)*algebraMap L K (h₀ j) ∈ (integralClosure ℤ K).toSubring) ∧
      (∀ (x : Vars → ℤ) j, (c₀:K)*MvPolynomial.eval (fun a => (x a : K))
        (MvPolynomial.map (algebraMap L K) (tensor j)) ∈ (integralClosure ℤ K).toSubring) ∧
      ∀ j, (MvPolynomial.map (algebraMap L K) (tensor j)).totalDegree ≤ deg := by
  classical
  choose n hn ha using fun j => fixedScalarClear (h₀ j)
  choose m hm hf using fun j => fixedPolynomialClear (tensor j)
  let c := ∏ j, n j * m j
  have hc (j : ι) : n j * m j ∣ c :=
    Finset.dvd_prod_of_mem (fun i => n i * m i) (Finset.mem_univ j)
  refine ⟨c, Finset.univ.sup (fun j => (tensor j).totalDegree),
    Finset.prod_pos (fun j _ => Nat.mul_pos (hn j) (hm j)), ?_⟩
  intro K _ _
  refine ⟨fun j => ha j c (dvd_trans (dvd_mul_right _ _) (hc j)) K,
    fun x j => hf j c (dvd_trans (dvd_mul_left _ _) (hc j)) K x, ?_⟩
  intro j
  simpa only [totalDegree, support_map_of_injective _ (algebraMap L K).injective] using
    (Finset.le_sup (f := fun i => (tensor i).totalDegree) (Finset.mem_univ j))

#print axioms fixedTensorSample
end Q484.Mixed
