import Q484.General.DenseSelection
import Q484.Scales.Paper

namespace Q484.JointCrystal
open Filter Q484.General Q484.Scales

theorem chainWindowScale {κ : Type} [Fintype κ] [DecidableEq κ]
    {word : κ} {w : κ → ℂ} {initial : Set (κ → ℤ)}
    {l k b d : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ}
    (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt word w initial k l b d r (j r) (q r) (pool r)) :
    let F := fun r => stageSystem w initial d (level b d) (cutoff b) r (j r)
    let m := fun r => Q484.Main.sampledIndex (F r) (pool r) (q r)
    PaperScale m (fun r => degree b r (j r)) ∧ 0 < 1/(b:ℝ) := by
  intro F m
  exact ⟨conditioned_scales (F:=F) (P:=pool) (q:=q) (k:=k) (p:=l) (e:=word) (x:=w)
    (j:=j) (d:=d) hb (hs.mono fun _ h => h.stage) (hs.mono fun _ h => h.sampling),
    one_div_pos.mpr (by exact_mod_cast hb)⟩
#print axioms chainWindowScale
end Q484.JointCrystal
