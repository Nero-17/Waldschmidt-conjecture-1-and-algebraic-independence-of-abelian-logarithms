import Q484.MixedSlots.FirstPeriodKernelNative

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal.NeroFirstCopy

variable {I D : Type} [AddCommGroup D]
    {E : I → Type} [∀ i, AddCommGroup (E i)]

theorem firstPeriodKernelInput
    (φ : Fin 4 → D →+ D)
    (r : ∀ i, E i →+ D)
    (e : ∀ i, killedBy 4900 (E i) ≃+ killedBy 4900 D)
    (he : ∀ i P, (e i P).val = r i P.val)
    (L : ∀ l : I × Fin 4, AddSubgroup (E l.1))
    (hL : ∀ l x, x ∈ L l ↔ 4900 • x = 0 ∧ φ l.2 (r l.1 x) = 0)
    {F : I × Fin 4 → Type} [∀ l, AddCommGroup (F l)]
    (u : ∀ l : I × Fin 4, E l.1 →+ F l)
    (ker : ∀ l, (u l).ker = L l) :
    ∀ (l : I × Fin 4) x, u l x = 0 ↔
      ∃ h : 4900 • x = 0, φ l.2 (e l.1 ⟨x,h⟩).val = 0 := by
  intro l x
  change x ∈ (u l).ker ↔ _
  rw [ker,hL]
  constructor
  · rintro ⟨h,hx⟩
    exact ⟨h,by rw [he]; exact hx⟩
  · rintro ⟨h,hx⟩
    rw [he] at hx
    exact ⟨h,hx⟩

theorem firstPeriodKernelInputFamily
    (φ : Fin 4 → D →+ D)
    (P : ∀ i, (E i →+ D) → Prop)
    (native : ∀ i, ∃ r : E i →+ D, P i r ∧
      ∃ e : killedBy 4900 (E i) ≃+ killedBy 4900 D,
        (∀ x, (e x).val = r x.val) ∧
        ∀ j, ∃ L : AddSubgroup (E i), Nat.card L = firstDenominator j ^ 2 ∧
          (∀ x, x ∈ L ↔ 4900 • x = 0 ∧ φ j (r x) = 0) ∧
          ∃ f : L ≃+ (φ j).ker, ∀ x, (f x).val = r x.val) :
    ∃ r : ∀ i, E i →+ D, (∀ i, P i (r i)) ∧
      ∃ e : ∀ i, killedBy 4900 (E i) ≃+ killedBy 4900 D,
        (∀ i x, (e i x).val = r i x.val) ∧
        ∃ L : ∀ l : I × Fin 4, AddSubgroup (E l.1),
          (∀ l, Nat.card (L l) = firstDenominator l.2 ^ 2) ∧
          (∀ l, ∃ f : L l ≃+ (φ l.2).ker, ∀ x, (f x).val = r l.1 x.val) ∧
          ∀ (F : I × Fin 4 → Type) [∀ l, AddCommGroup (F l)]
            (u : ∀ l : I × Fin 4, E l.1 →+ F l), (∀ l, (u l).ker = L l) →
            ∀ (l : I × Fin 4) x, u l x = 0 ↔
              ∃ h : 4900 • x = 0, φ l.2 (e l.1 ⟨x,h⟩).val = 0 := by
  choose r hr using native
  choose e he using fun i => (hr i).2
  choose L hL using fun l : I × Fin 4 => (he l.1).2 l.2
  refine ⟨r,fun i => (hr i).1,e,fun i => (he i).1,L,fun l => (hL l).1,
    fun l => (hL l).2.2,?_⟩
  intro F inst u ker
  exact firstPeriodKernelInput φ r e (fun i => (he i).1) L (fun l => (hL l).2.1) u ker

#print axioms firstPeriodKernelInput
#print axioms firstPeriodKernelInputFamily
end Q484.MixedSlots
