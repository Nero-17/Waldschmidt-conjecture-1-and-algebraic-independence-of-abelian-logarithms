import JActualBudget
import JActualScale

namespace Q484.N25

theorem jointPrimeBudget {ι D J κ : Type*} [Finite ι] [Finite D] [Finite J] [Finite κ]
    (b : ι → D → J → ℤ) (bad : κ → Finset ℕ)
    (a : ℤ) (ha : a ≠ 0) (d e : ℕ) :
    ∃ S : Finset ℕ,
      (∀ p ∈ S, Nat.Prime p ∧ (∀ k, p ∉ bad k) ∧
        (a : ZMod p) ≠ 0 ∧ (2 : ZMod p) ≠ 0 ∧ d < p ∧ e < p) ∧
      ∀ s t j, b s t j < (2 : ℤ) ^ S.card := by
  classical
  letI := Fintype.ofFinite κ
  let forbidden := Finset.univ.biUnion bad
  obtain ⟨B, hB⟩ := Q484.N24.kummer_common_threshold a ha d e
  have hinf : {p : ℕ | Nat.Prime p ∧ (B < p ∧ ∀ k, p ∉ bad k)}.Infinite := by
    intro hfin
    obtain ⟨m, hm⟩ := hfin.bddAbove
    obtain ⟨p, hp, hprime⟩ :=
      Nat.exists_infinite_primes (max (max B m) (forbidden.sup id) + 1)
    have hBp : B < p := by omega
    have hmp : m < p := by omega
    have hsup : forbidden.sup id < p := by omega
    have hav : ∀ k, p ∉ bad k := by
      intro k hk
      have hmem : p ∈ forbidden :=
        Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hk⟩
      exact (not_le_of_gt hsup) (Finset.le_sup (f := id) hmem)
    exact (not_le_of_gt hmp) (hm (show p ∈
      {r : ℕ | Nat.Prime r ∧ (B < r ∧ ∀ k, r ∉ bad k)} from ⟨hprime, hBp, hav⟩))
  obtain ⟨S, hs, hbudget⟩ := primeBudget b (fun p => B < p ∧ ∀ k, p ∉ bad k) hinf
  refine ⟨S, ?_, hbudget⟩
  intro p hp
  obtain ⟨hprime, hlarge, hav⟩ := hs p hp
  exact ⟨hprime, hav, hB p hprime hlarge⟩

end Q484.N25
