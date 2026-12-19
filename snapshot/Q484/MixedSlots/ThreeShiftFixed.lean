import Q484.Height.VectorTorsion

namespace Q484.MixedSlots
open Q484.Height

variable {Γ E : Type*} [Group Γ] [AddCommGroup E] [DistribMulAction Γ E]

theorem threeShiftFixed {F : Type*} [AddCommGroup F] [DistribMulAction Γ F]
    {N m : ℕ} (q : E →+ F) (q' : F →+ E) (onto : Function.Surjective q)
    (left : ∀ x, q' (q x) = m^2 • x) (g : Γ) (comm : ∀ x, q (g • x) = g • q x)
    (fixed : ∀ x : killedBy (m^2 * N) E, g • x.val = x.val)
    (y : killedBy N F) : g • y.val = y.val := by
  obtain ⟨x,hx⟩ := onto y.val
  have h : (m^2 * N) • x = 0 := by
    rw [Nat.mul_comm, mul_smul, ← left, hx, ← map_nsmul, show N • y.val = 0 from y.property,
      map_zero]
  have hfix : g • x = x := fixed ⟨x,h⟩
  rw [← hx, ← comm, hfix]

/-- A single source level suffices even when N shares prime factors with the degrees. -/
theorem threeShiftFixedAll {F : Fin 3 → Type*} [∀ i, AddCommGroup (F i)]
    [∀ i, DistribMulAction Γ (F i)] (N : ℕ)
    (q : ∀ i, E →+ F i) (q' : ∀ i, F i →+ E) (onto : ∀ i, Function.Surjective (q i))
    (left : ∀ i x, q' i (q i x) = ((![1,5,14] : Fin 3 → ℕ) i)^2 • x)
    (g : Γ) (comm : ∀ i x, q i (g • x) = g • q i x)
    (fixed : ∀ x : killedBy (25 * 196 * N) E, g • x.val = x.val) :
    ∀ i, ∀ y : killedBy N (F i), g • y.val = y.val := by
  intro i y
  apply threeShiftFixed (q i) (q' i) (onto i) (left i) g (comm i) _ y
  intro x
  have hd : ((![1,5,14] : Fin 3 → ℕ) i)^2 ∣ 25 * 196 := by
    fin_cases i <;> decide
  obtain ⟨a,ha⟩ := hd
  have h : (25 * 196 * N) • x.val = 0 := by
    rw [ha, Nat.mul_comm _ a, Nat.mul_assoc, mul_smul,
      show (((![1,5,14] : Fin 3 → ℕ) i)^2 * N) • x.val = 0 from x.property, smul_zero]
  exact fixed ⟨x.val,h⟩

#print axioms threeShiftFixed
#print axioms threeShiftFixedAll
end Q484.MixedSlots
