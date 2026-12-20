import Q484.JointCrystal.ManyBoxBasis
import Q484.JointCrystal.ManyNodeWindowDirection

namespace Q484.JointCrystal
open Q484.Main (sampledIndex)
open Q484.General Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open Q484.Upper Q484.Height Q484.CrystalFull Q484.Corners
open scoped Classical
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {d m : ℕ}
    (h : Fin d ≃ Q484.CrystalFull.Letter σ) (A₀ : Frame ℂ) (U : σ → Frame ℂ)
local notation "W" => Words σ m

theorem manyPairWindowDirection {β : Type} [Fintype β] [DecidableEq β] {n : ℕ}
    (coord : Fin n ≃ ↥(collapsedFull ↥((fullSelectionIndices (Fin (2*m)) (β × Fin d))ᶜ)
      (Fin (2*m) → β)) × W) :
    globalDirectionValue (fun _ : Fin (2*m) => manyBoxBasis h A₀ U)
      (pureCoordinates (2*m) (manyDirection σ ℂ ∘ h))
      (Equiv.arrowCongr (Equiv.refl (Fin (2*m))) h) coord =
      (fun r i => if (coord i).1 = r then pairColumn m A₀ U (coord i).2 else 0) :=
  manyNodeWindowDirection _ _ _ coord _ (manyBoxSample h A₀ U)

theorem manyPairBoxTargets {e : W} {initial : Set (W → ℤ)}
    {k₀ p b d₀ : ℕ} {j q : ℕ → ℕ} {pool : ℕ → Finset ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, DenseSelectedAt e (pairColumn m A₀ U)
      initial k₀ p b d₀ r (j r) (q r) (pool r)) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in atTop,
      let F := stageSystem (pairColumn m A₀ U) initial d₀ (level b d₀)
        (cutoff b) r (j r)
      let size₀ := sampledIndex F (pool r) (q r)
      let D := degree b r (j r)
      let target := globalFullTransform (fun _ : Fin (2*m) => manyBoxBasis h A₀ U)
        (pureCoordinates (2*m) (manyDirection σ ℂ ∘ h))
      ∀ {w : ℕ} (A : Matrix W (Fin w) ℤ) (C : Matrix (Fin w) W ℤ),
      w ≤ d₀ → C * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∀ (enum : Fin d₀ ≃ W),
      GridTargets size₀ D a (Equiv.arrowCongr (Equiv.refl (Fin (2*m))) h) target A enum := by
  have scale := curveBoxScales hb hs
  filter_upwards [curveBox_side (2*m) hb hs a, curveBox_coefficients hb hs a,
    scale.m_top.eventually (frequencyPackage (2*m) (d₀+1)), target_tolerance scale ha 0 le_rfl,
    scale.D_top.eventually (eventually_ge_atTop 1)] with r side coeff size tol hD
  intro F size₀ D target w A C hw hCA hA hQ enum
  obtain ⟨u,hu,ht⟩ := coeff A C hw hCA hA hQ
  obtain ⟨hA',hsides⟩ := side A hA
  unfold GridTargets
  intro ε A₀ q₀
  refine ⟨side_multiplier_pos (fun i => integral_side_norm_ge_one _ ?_)
    (by exact_mod_cast (show 1 ≤ D from hD)) (by positivity) (by norm_num),u,?_⟩
  · intro he
    have hi : (C*A) i i = 1 := by rw [hCA, Matrix.one_apply_eq]
    have hzero (y) : A y i = 0 := by
      obtain ⟨j,rfl⟩ := enum.surjective y
      exact congrFun he j
    simp [Matrix.mul_apply,hzero] at hi
  intro N _ _ hN G _ _ S T hi d' a₁ σ _ _ full
  obtain ⟨hq,htile⟩ := hsides enum
  have hp : size₀ ≤ size₀^(d₀+1) := Nat.le_self_pow (by omega) _
  have hbound (g : Fin (2*m) → Fin d) (i : Fin w) : ‖(A₀ g i : ℂ)‖ ≤ 2^(size₀^2) :=
    hA' (Equiv.arrowCongr (Equiv.refl (Fin (2*m))) h g) i
  refine size hN (hw.trans (Nat.le_succ _)) q₀ a₁ ((htile S T hi).trans hp)
    (fun i => (hq i).trans hp) full A₀ u target _ hbound hu tol.2.2.2 ?_
  intro g
  dsimp only [target]
  rw [manyBoxSample]
  exact ht (Equiv.arrowCongr (Equiv.refl (Fin (2*m))) h g)

#print axioms manyPairWindowDirection
#print axioms manyPairBoxTargets
end Q484.JointCrystal


