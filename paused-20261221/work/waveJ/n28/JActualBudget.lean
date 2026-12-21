import Mathlib
namespace Q484.N25
theorem primeBudget {ι D J : Type*} [Finite ι] [Finite D] [Finite J]
    (b : ι → D → J → ℤ) (P : ℕ → Prop)
    (hP : {r : ℕ | Nat.Prime r ∧ P r}.Infinite) :
    ∃ S : Finset ℕ, (∀ r ∈ S, Nat.Prime r ∧ P r) ∧
      ∀ s t j, b s t j < (2 : ℤ) ^ S.card := by
  classical
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite J
  let n := ∑ s, ∑ t, ∑ j, (b s t j).toNat
  obtain ⟨S, hS, hcard⟩ := hP.exists_subset_card_eq n
  refine ⟨S, fun r hr => hS hr, ?_⟩
  intro s t j
  have hle : (b s t j).toNat ≤ n := by
    unfold n
    calc
      _ ≤ ∑ k, (b s t k).toNat :=
        Finset.single_le_sum (f := fun k => (b s t k).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ u, ∑ k, (b s u k).toNat :=
        Finset.single_le_sum (f := fun u => ∑ k, (b s u k).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      _ ≤ ∑ v, ∑ u, ∑ k, (b v u k).toNat :=
        Finset.single_le_sum (f := fun v => ∑ u, ∑ k, (b v u k).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
  rw [hcard]
  have hlt : (b s t j).toNat < 2 ^ n := lt_of_le_of_lt hle Nat.lt_two_pow_self
  have hcast : ((b s t j).toNat : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hlt
  exact lt_of_le_of_lt (Int.self_le_toNat _) hcast
end Q484.N25
