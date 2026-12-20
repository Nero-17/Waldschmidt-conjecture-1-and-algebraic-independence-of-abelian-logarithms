import Q484.JointCrystal.CurveFullWindow

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {I K : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
local notation "J" => PairIndex I

theorem selected_anchor {k k₀ l b d : ℕ}
    {e : FrameWord I J k} {w : FrameWord I J k → ℂ}
    {G : Set (FrameWord I J k → ℤ)} {j q : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (a : MarkIndex I J ⊕ Fin 5 → ℕ)
    (hk : 0 < k₀) (hb : 0 < b)
    (ht : Tendsto (fun r => Q484.Main.stageSize d (level b d r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e w G k₀ l b d r (j r) (q r) (S r)) :
    let F := fun r => stageSystem w G d (level b d) (cutoff b) r (j r)
    let m := fun r => Q484.Main.sampledIndex (F r) (S r) (q r)
    Tendsto m atTop atTop ∧
    ∀ᶠ r in atTop, prevBits b r (j r) ≤ m r ^ 3 ∧
      (∃ v ∈ equationSpace ℂ (F r), ‖w - v‖ ≤ ((2:ℝ)^((m r / 2)^5))⁻¹) ∧
      ∃! y : Node I J (m r ^ k₀), ∀ i, (y i).val = a i := by
  classical
  intro F m
  have htop : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ht
    filter_upwards [sel] with r hs
    exact hs.sampling.2.2.2.1
  letI := Fintype.ofFinite (MarkIndex I J ⊕ Fin 5)
  refine ⟨htop, ?_⟩
  filter_upwards [sel, eventually_ge_atTop 1, htop.eventually
    (eventually_gt_atTop (Finset.univ.sup a))] with r hs hr hm
  obtain ⟨_,hbits,hclose⟩ := selected_index_close hb hr hs
  have hbound (i) : a i < m r ^ k₀ :=
    ((Finset.le_sup (f := a) (Finset.mem_univ i)).trans_lt hm).trans_le
      (Nat.le_self_pow (Nat.ne_of_gt hk) _)
  exact ⟨hbits,hclose,fun i => ⟨a i,hbound i⟩,fun _ => rfl,
    fun y hy => funext fun i => Fin.ext (hy i)⟩

#print axioms selected_anchor
end Q484.JointCrystal
