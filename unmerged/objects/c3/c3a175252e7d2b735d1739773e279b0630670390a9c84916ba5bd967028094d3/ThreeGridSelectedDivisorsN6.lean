import Q484.General.DenseSelection

namespace Q484.Crystal.NeroFirstCopy
open Q484.General Q484.Main Q484.Scales Filter

theorem firstSelectedDivisorsN6 {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {initial : Set (κ → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ}
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e h initial k p b d r (j r) (q r) (P r)) :
    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    ∀ᶠ r in atTop, NeZero (N r) ∧ q r ∣ N r ∧ ∀ l : ↥(P r), l.val ∣ N r := by
  intro F N
  filter_upwards [sel] with r hs
  obtain ⟨_,_,_,_,_,hn,hq,hd,_⟩ := hs.sampling
  exact ⟨⟨hn.ne'⟩,hq,hd⟩

#print axioms firstSelectedDivisorsN6
end Q484.Crystal.NeroFirstCopy
