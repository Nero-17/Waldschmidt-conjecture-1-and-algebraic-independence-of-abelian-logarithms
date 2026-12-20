import Q484.JointCrystal.ManyNodeTorsionField
import Q484.SingleCrystal.ChainTowerPlaces
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.General Q484.Upper Q484.Stopping
attribute [local instance] primeFact weierstrassAction
noncomputable section
set_option maxHeartbeats 1200000
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (h N : ℕ) (hn : N ≠ 0)

open Q484.Readout

open Q484.Division IntermediateField
variable [NeZero N] [IsGalois K L]


open Filter Q484.Scales NumberField Q484.Local
variable [NumberField K]

include d in
theorem curveActualTowerDegree {m degree : ℕ → ℕ} (scale : PaperScale m degree)
    {k : ℕ} (hk : 0 < k) (D : ℕ → IntermediateField K L)
    [∀ j, FiniteDimensional K (D j)]
    (size : ∀ᶠ j in atTop, Module.finrank K (D j) ≤ (m j ^ k) ^ (Fintype.card (Fin 2)^2+Fintype.card (Fin 2)+1))
    (tower : ℕ → IntermediateField K L)
    (layer : ∀ᶠ j in atTop, ∀ hn : m j ^ k ≠ 0,
      tower j = D j ⊔ IntermediateField.fixedField (manyNodeLetterAct d (m j ^ k) hn).ker) :
    ∀ᶠ j in atTop, Module.finrank K (tower j) ≤ (m j ^ k) ^ (7 + 4 * (Fintype.card σ + 1)) := by
  filter_upwards [size,layer,scale.m_top.eventually (eventually_gt_atTop 0)] with j h₁ h₂ hm
  have hn : m j ^ k ≠ 0 := pow_ne_zero _ hm.ne'
  letI : NeZero (m j ^ k) := ⟨hn⟩
  let A := IntermediateField.fixedField (manyNodeLetterAct d (m j ^ k) hn).ker
  have hf := manyNodeTorsionField d (m j ^ k)
  letI : FiniteDimensional K A := hf.1
  rw [h₂ hn,pow_add]
  simp only [Fintype.card_fin] at h₁
  exact (IntermediateField.finrank_sup_le (D j) A).trans (Nat.mul_le_mul h₁ hf.2.2.2)

#print axioms curveActualTowerDegree
end
end Q484.JointCrystal
