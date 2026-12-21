import JSHeightAbsolute
import JQHeightCover

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Filter
open scoped CategoryTheory.MonObj Topology
namespace Q484.AddChange
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {n : ℕ}
    (e : A.variety.left ⟶ space (Fin n) K)
    (z : A.pointsOver (AlgebraicClosure K))

def segreMultipleValue (m : ℕ) (r : ℝ) : Prop :=
  ∃ (a b : Fin n)
    (ha : (m • z).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K a)
    (hb : (-(m • z)).toMul.left (⊥ : PrimeSpectrum (AlgebraicClosure K)) ∈ e ⁻¹ᵁ U K b)
    (T : IntermediateField K (AlgebraicClosure K)) (nt : NumberField T)
    (w : Fin n × Fin n → T),
    letI := nt
    w (a,b) = 1 ∧
    (∀ i j, T.val (w (i,j) / w (a,b)) =
      pivotRatios e a (m • z) ha i * pivotRatios e b (-(m • z)) hb j) ∧
    r = Height.logHeight w / Module.finrank ℚ T / (m : ℝ)^2

theorem segreMultipleValue_exists (m : ℕ) : ∃ r, segreMultipleValue e z m r := by
  obtain ⟨a,b,ha,hb,T,nt,w,hw,hi,hj,hij⟩ := segreChartFieldExists e (m • z)
  letI := nt
  refine ⟨_, a,b,ha,hb,T,nt,w,hw,?_,rfl⟩
  intro i j
  rw [hw, div_one, hij i j, map_mul, hi, hj]

variable (h : A.pointsOver (AlgebraicClosure K) → ℝ) (C : ℝ)
    (q : ∀ (m : ℕ) y, h (m • y) = (m : ℝ)^2 * h y)
    (bound : silvermanWitnessBound (A := A) e h C)
include q bound

theorem segreMultipleValue_error {m : ℕ} (hm : 0 < m) {r : ℝ}
    (hr : segreMultipleValue e z m r) :
    |r - (h z + h (-z))| ≤ 2 * C / (m : ℝ)^2 := by
  obtain ⟨a,b,ha,hb,T,nt,w,_,hw,he⟩ := hr
  letI := nt
  rw [he]
  exact silverman_segre_normalized_bounds e h C q bound m hm z a b ha hb T.val w hw

theorem segreMultipleValue_tendsto (v : ℕ → ℝ)
    (hv : ∀ m, 0 < m → segreMultipleValue e z m (v m)) :
    Tendsto v atTop (𝓝 (h z + h (-z))) := by
  have ht : Tendsto (fun m : ℕ => 2 * C / (m : ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun m : ℕ => h z + h (-z) - 2 * C / (m : ℝ)^2) atTop
      (𝓝 (h z + h (-z))) by simpa using (tendsto_const_nhds (x := h z + h (-z))).sub ht)
    (show Tendsto (fun m : ℕ => h z + h (-z) + 2 * C / (m : ℝ)^2) atTop
      (𝓝 (h z + h (-z))) by simpa using (tendsto_const_nhds (x := h z + h (-z))).add ht)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    linarith [(abs_le.mp (segreMultipleValue_error e z h C q bound hm (hv m hm))).1]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    linarith [(abs_le.mp (segreMultipleValue_error e z h C q bound hm (hv m hm))).2]

theorem segreMultipleValue_choice_independent (v w : ℕ → ℝ)
    (hv : ∀ m, 0 < m → segreMultipleValue e z m (v m))
    (hw : ∀ m, 0 < m → segreMultipleValue e z m (w m)) :
    Tendsto (fun m => v m - w m) atTop (𝓝 0) := by
  simpa using (segreMultipleValue_tendsto e z h C q bound v hv).sub
    (segreMultipleValue_tendsto e z h C q bound w hw)

end Q484.AddChange
