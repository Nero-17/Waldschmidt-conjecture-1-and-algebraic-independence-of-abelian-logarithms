import Q484.MovingCompare.OrbitRegisterField
import Q484.MovingCompare.OrbitPrimaryScale
import Q484.MovingCompare.OrbitWaveScale

namespace Q484.SingleCrystal
open Q484.MovingCompare Q484.Scales Q484.Smooth Q484.Division Filter
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

structure ChainNumbers (u m deg len : ℕ) (x W R prec height : ℝ) : Prop where
  hu : 1024 ≤ u
  hlen : len ≤ u
  hx : 0 ≤ x
  hx' : (u:ℝ)^1203 ≤ x^3
  hwave : (waveIndices x).card ≤ 2^u
  hW : (u:ℝ)+2 ≤ W
  hR : 128*(u:ℝ) ≤ R
  hprec : 200*(u:ℝ)*(W*R) ≤ prec
  hle : prec ≤ height
  hscale : (u:ℝ)^400*(W*R+height+1) ≤ (2:ℝ)^u
  hdeg : m^deg ≤ 2^u

theorem curveChainNumbers {m D : ℕ → ℕ} (scale : PaperScale m D) {k b d : ℕ}
    (hk : 2 ≤ k) (hb : 0 < b) (hd : 1 ≤ d) (exponent z : ℕ)
    (hde : d+1 ≤ exponent+135) (Z : ℝ) :
    let a := 1 / (b:ℝ)
    let C := ((exponent+135:ℕ):ℝ)
    0 < a ∧ 0 < C ∧ ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let W := (m i:ℝ)*R^C
      let u := auxU k (m i)
      let prec := precision a (m i) (D i)
      let len := k*(3*2^k)
      ChainNumbers u (m i) (z+1) len (gridY (m i)) W R prec (prec+3*(m i:ℝ)^10) ∧
      (∀ (K : Type) [Field K] [NumberField K],
        (Module.finrank ℚ K : ℝ) + rootDiscr K ≤ Z*(m i:ℝ)^z →
        Module.finrank ℚ K ≤ (m i)^(z+1) ∧
        |(NumberField.discr K : ℝ)| ≤ ((m i:ℝ)^(z+1))^(Module.finrank ℚ K)) ∧
      ∀ {dim E : ℕ} {B : ℝ}, dim ≤ 2^(u/2) → (E:ℝ) ≤ (m i:ℝ)*R^d →
        1 ≤ B → B+1 ≤ 2^((m i:ℝ)*R^d) →
        let M := gridM u E
        let P := gridP u E
        let δ := (1/2:ℝ)^(⌈precision 0 (m i) (D i) * R ^ ((d+2:ℕ):ℝ)⌉₊/8)
        (M:ℝ) ≤ W ∧ (P:ℝ) ≤ W ∧ u^400 ≤ 2*u+2*M+1 ∧
        (2*u+2*M+1)*u^3 ≤ P ∧
        (dim:ℝ)^len * ((len+1:ℕ):ℝ) * (B+δ)^len * δ ≤ 1 / (2:ℝ)^(P+u+2) := by
  intro a C
  have ha : 0 < a := by unfold a; positivity
  have hk' : 0 < k := by omega
  refine ⟨ha, by unfold C; positivity, ?_⟩
  filter_upwards [eventual_orbit_primary scale hk' hd,
    orbit_separate_scale scale hk' (exponent+5) ha,
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 1024),
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop (k*(3*2^k))),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    orbit_wave_scale scale hk, scale.m_top.eventually (orbit_register_field Z z),
    scale.m_top.eventually (grid_size hk' (z+1))] with i hp hs hu hl hR hw hf hg
  intro R W u prec len
  obtain ⟨hx,hx',hwave⟩ := hw
  obtain ⟨hW,hR₀,hprec,hle,hscale,_⟩ := hs
  refine ⟨⟨hu,hl,hx,hx',hwave,hW,hR₀,hprec,hle,hscale,hg⟩,hf,?_⟩
  intro dim E B hdim he hb₁ hb₂
  obtain ⟨hM,hP,hm,hp₀,herr⟩ := hp hdim he hb₁ hb₂
  have hbudget : (m i:ℝ)*R^d*R ≤ W := by
    unfold W C
    rw [Real.rpow_natCast,mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hde) (Nat.cast_nonneg _)
  exact ⟨hM.trans hbudget,hP.trans hbudget,hm,hp₀,herr⟩

#print axioms curveChainNumbers
end Q484.SingleCrystal
