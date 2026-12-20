import Q484.JointCrystal.ManyDyadicScale
import Q484.JointCrystal.Entry75JinCutPhase
import Q484.SignedDirection.UnifiedGuardLiftCost
import Q484.HeightGrid.Shear
namespace Q484.JointCrystal
open Q484.Scales Q484.HeightGrid Q484.Crystal Filter
set_option maxHeartbeats 2600000

theorem unifiedGuardPackingRest {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    (q : ℕ) [Fact q.Prime] (k ext : ℕ) {γ α u power : ℝ}
    (hγ : 0 < γ) (ha : 0 < α) (hu : 0 ≤ u) (hr : u+2 ≤ power) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let P := precision α m (deg i)
    let M := (m:ℝ)*R^u
    let cap := P*R^u*Real.log 2
    let lift := 2 * (⌈M / (Real.log q / Real.log 2)⌉₊:ℝ) * Real.log q
    M*((k:ℝ)+1) ≤ (m:ℝ)*R^power ∧ M*k ≤ 40*(P-P/2) ∧
    R^(-γ)*(Module.finrank ℚ L:ℝ) < 2 ∧
    (∀ (costU polyCost small : ℝ) (T den : ℕ), costU ≤ cap → polyCost ≤ cap →
      small * Real.log 2 ≤ cap → (T:ℝ)*Real.log den ≤ cap →
      costU + 2*polyCost + lift + (small*Real.log 2 + T*Real.log den) ≤
        (P*R^power)*Real.log 2) ∧
    (∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [FiniteDimensional K F]
      [IsScalarTower ℚ K F] (N : ℕ) (sz : ℝ), N ≤ m^k → Module.finrank K F ≤ N^ext →
      ((Module.finrank ℚ K*(m^k)^ext:ℕ):ℝ) ≤ 2^sz → (Module.finrank ℚ F:ℝ) ≤ 2^sz) ∧
    ∀ (I J ι κ : Type) [Fintype I] [Fintype J] [Fintype (Col ι κ)] (d : ℕ)
      (_ : Fin d ≃ Col ι κ),
      Fintype.card (MarkParam (I ⊕ Option (Col ι κ)) J) =
        (Fintype.card I + (d+1))*2 + Fintype.card J + (Fintype.card I + (d+1)) := by
  filter_upwards [manyDyadicMinor paper L hγ,
    Q484.HeightGrid.entry75JinCutPhase paper k ha (show u+1 ≤ power by linarith),
    unifiedGuardLiftBudget paper q hu (show u+1 ≤ u+1 by exact le_rfl),
    (smooth_top.comp paper.m_top).eventually (eventually_ge_atTop 6),
    paper.D_top.eventually (eventually_ge_atTop 1)] with i minor phase liftBound hR hD
  intro m R P M cap lift
  change 6 ≤ R at hR
  refine ⟨phase.1,phase.2.1,minor,?_,?_,?_⟩
  · intro costU polyCost small T den hc hp hs ht
    have hlog := Real.log_pos (show (1:ℝ)<2 by norm_num)
    have hr₀ : 0 < R := by linarith
    have hr₁ : 1 ≤ R := by linarith
    have hmp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow (by exact_mod_cast hD) (by positivity : 0 ≤ 2*α))
    have hpp := (Nat.cast_nonneg _).trans hmp
    have hl : lift ≤ (m:ℝ)*R^(u+1)*Real.log 2 := by
      simpa only [zero_add] using liftBound 0 (by change 0 ≤ M * Real.log 2; unfold M; positivity)
    have hcap : cap ≤ P*R^(u+1)*Real.log 2 := by
      unfold cap
      gcongr <;> linarith
    have hl' : lift ≤ P*R^(u+1)*Real.log 2 := hl.trans (by gcongr)
    have hbig : 6*(P*R^(u+1)*Real.log 2) ≤ P*R^power*Real.log 2 := by
      calc
        _ ≤ R*(P*R^(u+1)*Real.log 2) := mul_le_mul_of_nonneg_right hR (by positivity)
        _ = P*R^(u+1+1)*Real.log 2 := by rw [Real.rpow_add_one hr₀.ne' (u+1)]; ring
        _ ≤ _ := by gcongr <;> linarith
    linarith only [hc,hp,hs,ht,hcap,hl',hbig]
  · intro F _ _ _ _ _ N sz hn hd hz
    rw [← Module.finrank_mul_finrank ℚ K F]
    exact le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (hd.trans (Nat.pow_le_pow_left hn ext)))) hz
  · intro I J ι κ _ _ _ d ix
    have he : Fintype.card (Col ι κ) = d := by simpa using Fintype.card_congr ix.symm
    simp only [MarkParam,MarkIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,
      Fintype.card_fin,he]
#print axioms unifiedGuardPackingRest
end Q484.JointCrystal
