import Mathlib

namespace Q484.MixedSlots
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [CharP K 3]
set_option maxHeartbeats 1200000

theorem firstPeriodCubeDescent (S : IntermediateField F K)
    (generate : ∀ T : Subfield K, (∀ a : F, algebraMap F K a ∈ T) →
      (∀ x : K, x ^ 3 ∈ T) → ∀ x : K, x ∈ T)
    (n : ℕ) (hn : ∀ x : K, x ^ ((3 : ℕ) ^ n) ∈ S) : ∀ x : K, x ∈ S := by
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    let T := S.toSubfield.comap (iterateFrobenius K 3 n)
    have hF (a : F) : algebraMap F K a ∈ T := by
      change iterateFrobenius K 3 n (algebraMap F K a) ∈ S
      rw [iterateFrobenius_def]
      exact pow_mem (S.algebraMap_mem a) _
    have hK (x : K) : x ^ 3 ∈ T := by
      change iterateFrobenius K 3 n (x ^ 3) ∈ S
      rw [iterateFrobenius_def,← pow_mul,mul_comm,← pow_succ]
      exact hn x
    intro x
    have h := generate T hF hK x
    change iterateFrobenius K 3 n x ∈ S at h
    rwa [iterateFrobenius_def] at h

theorem firstPeriodCubeUniform [FiniteDimensional F K]
    (S : IntermediateField F K)
    (point : ∀ x : K, ∃ n : ℕ, x ^ ((3 : ℕ) ^ n) ∈ S) :
    ∃ n : ℕ, ∀ x : K, x ^ ((3 : ℕ) ^ n) ∈ S := by
  classical
  let b := Module.finBasis F K
  choose m hm using fun i => point (b i)
  let n := ∑ i, m i
  have h (i) : (b i) ^ ((3 : ℕ) ^ n) ∈ S := by
    have le : m i ≤ n :=
      Finset.single_le_sum (f:=m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
    rw [hd,pow_add,pow_mul]
    exact pow_mem (hm i) _
  refine ⟨n,?_⟩
  intro x
  change iterateFrobenius K 3 n x ∈ S
  rw [← b.sum_repr x,map_sum]
  apply sum_mem
  intro i _
  rw [Algebra.smul_def,map_mul,iterateFrobenius_def,iterateFrobenius_def]
  exact mul_mem (pow_mem (S.algebraMap_mem _) _) (h i)

theorem firstPeriodCubeGenerate (C : Subfield K) (deg : Module.finrank C K = 3)
    (a : F) (ha : algebraMap F K a ∉ C)
    (U : Subfield K) (hC : ∀ x : C, x.val ∈ U)
    (hF : ∀ x : F, algebraMap F K x ∈ U) : ∀ x : K, x ∈ U := by
  let T : IntermediateField C K := { U with algebraMap_mem' := hC }
  have pos : 0 < Module.finrank C K := by omega
  letI : FiniteDimensional C K := FiniteDimensional.of_finrank_pos pos
  have ht : 2 ≤ Module.finrank C T := by
    have hp : 0 < Module.finrank C T := Module.finrank_pos
    by_contra h
    have he : Module.finrank C T = 1 := by omega
    obtain ⟨z,hz⟩ := (Module.finrank_eq_one_iff_of_nonzero (1 : T) one_ne_zero).mp he
      (⟨algebraMap F K a,hF a⟩ : T)
    rw [Algebra.smul_def,mul_one] at hz
    have hx : z.val = algebraMap F K a := congrArg Subtype.val hz
    apply ha
    rw [← hx]
    exact z.property
  have mul := Module.finrank_mul_finrank C T K
  rw [deg] at mul
  have h : Module.finrank T K = 1 := by
    have hp : 0 < Module.finrank T K := Module.finrank_pos
    by_contra h
    have hh : 2 ≤ Module.finrank T K := by omega
    have low := Nat.mul_le_mul ht hh
    omega
  intro x
  obtain ⟨z,hz⟩ := (Module.finrank_eq_one_iff_of_nonzero (1 : K) one_ne_zero).mp h x
  rw [Algebra.smul_def,mul_one] at hz
  rw [← hz]
  exact z.property

theorem firstPeriodCubeSeparable [FiniteDimensional F K]
    (C : Subfield K) (cubes : ∀ x : C, ∃ y : K, y ^ 3 = x.val)
    (deg : Module.finrank C K = 3) (a : F) (ha : algebraMap F K a ∉ C)
    (S : IntermediateField F K) (sep : ∀ x : K, x ∈ S → IsSeparable F x)
    (point : ∀ x : K, ∃ n : ℕ, x ^ ((3 : ℕ) ^ n) ∈ S) : Algebra.IsSeparable F K := by
  obtain ⟨n,hn⟩ := firstPeriodCubeUniform S point
  have generate : ∀ T : Subfield K, (∀ z : F, algebraMap F K z ∈ T) →
      (∀ x : K, x ^ 3 ∈ T) → ∀ x : K, x ∈ T := by
    intro T hF hK
    refine firstPeriodCubeGenerate C deg a ha T ?_ hF
    intro x
    obtain ⟨y,hy⟩ := cubes x
    rw [← hy]
    exact hK y
  exact ⟨fun x => sep x (firstPeriodCubeDescent S generate n hn x)⟩

#print axioms firstPeriodCubeSeparable
end Q484.MixedSlots
