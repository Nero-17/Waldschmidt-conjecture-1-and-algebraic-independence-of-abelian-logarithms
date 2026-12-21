import Mathlib

namespace Q484.End48

variable {V : Type*} [Fintype V]

private theorem orbit_five_aux (f : Equiv.Perm V) (h5 : f ^ 5 = 1)
    (s : Finset V) (closed : ∀ x, f x ∈ s ↔ x ∈ s)
    (moves : ∀ x ∈ s, f x ≠ x) : 5 ∣ s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with hs | ⟨a, ha⟩
    · simp [hs]
    let b := f a
    let c := f b
    let d := f c
    let e := f d
    have ab : f a = b := rfl
    have bc : f b = c := rfl
    have cd : f c = d := rfl
    have de : f d = e := rfl
    have ea : f e = a := by
      have ht := congrArg (fun g : Equiv.Perm V => g a) h5
      simpa [pow_succ, e, d, c, b] using ht
    have ne := moves a ha
    have h₁ : a ≠ b := by grind
    have h₂ : a ≠ c := by grind
    have h₃ : a ≠ d := by grind
    have h₄ : a ≠ e := by grind
    have h₅ : b ≠ c := by grind
    have h₆ : b ≠ d := by grind
    have h₇ : b ≠ e := by grind
    have h₈ : c ≠ d := by grind
    have h₉ : c ≠ e := by grind
    have h₁₀ : d ≠ e := by grind
    let t : Finset V := {a, b, c, d, e}
    have size : t.card = 5 := by
      simp [t, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]
    have hb : b ∈ s := (closed a).mpr ha
    have hc : c ∈ s := (closed b).mpr hb
    have hd : d ∈ s := (closed c).mpr hc
    have he : e ∈ s := (closed d).mpr hd
    have sub : t ⊆ s := by
      intro x hx
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have inv : ∀ x, f x ∈ t ↔ x ∈ t := by
      intro x
      have i₁ : f x = f e ↔ x = e := f.injective.eq_iff
      have i₂ : f x = f a ↔ x = a := f.injective.eq_iff
      have i₃ : f x = f b ↔ x = b := f.injective.eq_iff
      have i₄ : f x = f c ↔ x = c := f.injective.eq_iff
      have i₅ : f x = f d ↔ x = d := f.injective.eq_iff
      simp only [t, Finset.mem_insert, Finset.mem_singleton]
      grind
    have smaller : s \ t ⊂ s := by
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h ha)).2 (by simp [t])
    have rest := ih (s \ t) smaller
      (by intro x; simp only [Finset.mem_sdiff, closed x, inv x])
      (fun x hx => moves x (Finset.mem_sdiff.mp hx).1)
    have card := Finset.card_sdiff_of_subset sub
    have bound := Finset.card_le_card sub
    omega

theorem orbit_five_dvd (f : Equiv.Perm V) (z : V) (h5 : f ^ 5 = 1)
    (hfix : ∀ x, f x = x ↔ x = z) : 5 ∣ Fintype.card V - 1 := by
  classical
  have hz := (hfix z).mpr rfl
  have stable : ∀ x, f x ∈ Finset.univ.erase z ↔ x ∈ Finset.univ.erase z := by
    intro x
    have iff : f x = z ↔ x = z := by
      exact ⟨fun h => f.injective (h.trans hz.symm), fun h => by rw [h, hz]⟩
    simp [iff]
  have result := orbit_five_aux f h5 (Finset.univ.erase z) stable
    (fun x hx h => (Finset.mem_erase.mp hx).1 ((hfix x).mp h))
  simpa [Finset.card_erase_of_mem] using result

theorem orbit_five_mod (f : Equiv.Perm V) (z : V) (h5 : f ^ 5 = 1)
    (hfix : ∀ x, f x = x ↔ x = z) : Fintype.card V % 5 = 1 := by
  have h := orbit_five_dvd f z h5 hfix
  have hp := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨z⟩)
  omega

end Q484.End48
