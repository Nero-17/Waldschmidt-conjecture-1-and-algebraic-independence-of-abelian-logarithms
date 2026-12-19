import Q484.Main.SelectedSequence
import Q484.SignedFull.ScaledPool
import Q484.Scales.Negligible

namespace Q484.Height
open Q484.Main Q484.Signed Q484.Scales Filter

theorem marked_level_coprime {κ : Type} [Fintype κ] [DecidableEq κ]
    {b d p k n : ℕ} {j q m s : ℕ → ℕ}
    {F : ℕ → Set (κ → ℤ)} {e : κ} {h : κ → ℂ}
    (hb : 0 < b) (hj : ∀ᶠ t in atTop, j t < d) (hn : 0 < n)
    (sel : ∀ᶠ t in atTop, m t = sampledIndex (F t) (scaledPool b j t) (q t) ∧
      ConditionedAt e h (F t) (scaledPool b j t) p k (s t) (q t)) :
    ∀ᶠ t in atTop, Nat.Coprime n (m t ^ k) := by
  obtain ⟨_,_,_,nonempty⟩ := scaled_pool hb hj
  filter_upwards [nonempty, (window_top_stages hb hj).eventually (eventually_ge_atTop n), sel]
    with t hne hw hs
  obtain ⟨hm,hq,_,large,_⟩ := hs
  have lower (l : ℕ) (hl : l ∈ scaledPool b j t) : n < l :=
    lt_of_le_of_lt hw (Finset.mem_Ioc.mp (Finset.mem_filter.mp hl).1).1
  have cop (l : ℕ) (hl : l.Prime) (h : n < l) : n.Coprime l :=
    (hl.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le_of_lt h) (Nat.le_of_dvd hn hd))).symm
  obtain ⟨l,hl⟩ := hne
  rw [hm,sampledIndex]
  exact ((cop _ hq ((lower l hl).trans (large l hl))).mul_right
    ((Nat.coprime_prod_right_iff.mpr (fun a ha =>
      cop a (Finset.mem_filter.mp ha).2 (lower a ha))).pow_right _)).pow_right _

#print axioms marked_level_coprime
end Q484.Height
