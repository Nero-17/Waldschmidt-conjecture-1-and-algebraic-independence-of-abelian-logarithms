import JPackSevenJetLimit
open Filter Topology
namespace Q484.PackSeven

theorem integerBox_tendsto (d L : ℕ) (hL : 1 ≤ L) :
    Tendsto (fun n : ℕ => integerBox d (2 ^ n * L)) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun _ => Finset.empty_subset _)
  | @insert u s hu ih =>
    have he : ∀ᶠ n : ℕ in atTop, u ∈ integerBox d (2 ^ n * L) := by
      filter_upwards [eventually_ge_atTop (∑ i, (u i).natAbs)] with n hn
      apply mem_box.mpr
      intro i
      have hi : (u i).natAbs ≤ ∑ j, (u j).natAbs :=
        Finset.single_le_sum (f := fun j => (u j).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hpow : n ≤ 2 ^ n := (show n < 2 ^ n from Nat.lt_two_pow_self).le
      have hmul : 2 ^ n ≤ 2 ^ n * L := by simpa using Nat.mul_le_mul_left (2 ^ n) hL
      have hnat : (u i).natAbs ≤ 2 ^ n * L := hi.trans (hn.trans (hpow.trans hmul))
      rw [← Int.natCast_natAbs]
      exact_mod_cast hnat
    filter_upwards [he, ih] with n hun hsn
    exact Finset.insert_subset hun hsn

theorem box_cutoff_of_hasSum {d L : ℕ} (hL : 1 ≤ L)
    (F : (Fin d → ℤ) → ℂ) (S : ℂ) (hS : HasSum F S)
    (hs : Summable (fun n => ‖∑ u ∈ integerShell d L n, F u‖))
    (q : ℕ) (hb : ‖∑' n, ∑ u ∈ integerShell d L n, F u‖ ≤ (1/2 : ℝ)^q) :
    ‖S - ∑ u ∈ integerBox d L, F u‖ ≤ (1/2 : ℝ)^q := by
  obtain ⟨T,ht,he⟩ := box_cutoff_limit F hs q hb
  have h : Tendsto (fun s : Finset (Fin d → ℤ) => ∑ u ∈ s, F u) atTop (𝓝 S) := hS
  have heq : S = T := tendsto_nhds_unique (h.comp (integerBox_tendsto d L hL)) ht
  rwa [heq]

end Q484.PackSeven
