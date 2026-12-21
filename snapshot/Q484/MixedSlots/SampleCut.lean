import Q484.OneEquation.SampleCut
import Q484.MixedSlots.Stopping
namespace Q484.MixedSlots
open Q484.OneEquation
open Q484.General Q484.Stopping Q484.Criterion Q484.Readout Q484.NodeVary
open Q484.Scales Q484.MovingCompare Q484.Upper
open Filter Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {ι θ F : Type} [Fintype θ] [DecidableEq θ] [Fintype ι] [DecidableEq ι]
  [Field F] {d : ℕ}


theorem slotTensorOrbit {κ : Type} [Fintype κ] [DecidableEq κ] (k : ℕ)
    (T : Matrix κ κ (MvPolynomial θ ℚ))
    (w : (Fin k → κ) → ℂ) (Y : (ι → ℂ) → (Fin k → κ) → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Y z = (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) u))).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^D) :
    ∃ (d : ℕ) (L : Matrix κ κ (MvPolynomial θ ℤ)), 0 < d ∧
      (∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j) ∧
      ∀ z, ∃ u : Option θ → ℂ,
        Y z = ((tensorMatrix k (scaledFamily L)).map (eval₂Hom (Int.castRingHom ℂ) u)).mulVec w ∧
        ‖u‖ ≤ max C ‖(d : ℂ)⁻¹‖ * (1+‖z‖)^D := by
  obtain ⟨d,L,hd,hL⟩ := clear_matrix T
  refine ⟨d,L,hd,hL,?_⟩
  intro z
  obtain ⟨u,hu,hb⟩ := orbit z
  refine ⟨fun i => Option.elim i (d : ℂ)⁻¹ u, ?_, ?_⟩
  · rw [tensorMatrix_map, scaledFamily_eval]
    change Y z = (tensorMatrix k ((d : ℂ)⁻¹ • L.map (eval₂Hom (Int.castRingHom ℂ) u))).mulVec w
    rw [cleared_eval hL, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne'), hu]
  · have hmax : 0 ≤ max C ‖(d : ℂ)⁻¹‖ := le_max_of_le_right (norm_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    cases i with
    | none =>
      exact (le_max_right _ _).trans (le_mul_of_one_le_right hmax
        (one_le_pow₀ (by simp)))
    | some i =>
      exact ((norm_le_pi_norm u i).trans hb).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

variable {κ : Type} [Fintype κ] [DecidableEq κ]
theorem slotOrbitCut (k : ℕ) (T : Matrix κ κ (MvPolynomial θ ℚ))
    (w : (Fin (k+1) → κ) → ℂ) (Y : (ι → ℂ) → (Fin (k+1) → κ) → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Y z = (tensorMatrix (k+1) (T.map (eval₂Hom (Rat.castHom ℂ) u))).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (c : (Fin (k+1) → κ) → ℚ)
    (b : ℂ) (ha : aeval a f ≠ 0) (hb : b ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (Y z) = b * aeval z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![Y v₁, Y v₂])
    {p : ℕ} (n m deg : ℕ → ℕ) (initial : Set ((Fin (k+1) → κ) → ℤ)) (F : ℕ → Set ((Fin (k+1) → κ) → ℤ))
    (hn : Tendsto n atTop atTop)
    (stop : ∀ᶠ r in atTop, SlotStoppedAt (k+1) T w p (n r) (deg r) (m r) initial (F r))
    (B : ℕ) :
    ∀ᶠ r in atTop,
      2 ≤ finrank ℂ (equationSpace ℂ (F r)) ∧
      finrank ℚ (equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c) :
        Submodule ℚ ((Fin (k+1) → κ) → ℚ)) < finrank ℚ (equationSpace ℚ (F r)) ∧
      ∀ (z : ι → ℂ) (t : ℂ), ‖z‖ ≤ (m r:ℝ)^B → ‖t‖ ≤ (m r:ℝ)^B →
        ∃ y ∈ equationSpace ℂ (F r) ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap,
          ‖t • ((Y z) - (aeval z f / aeval a f) •
            (Y a)) - y‖ ≤ ((2:ℝ)^((m r)^4))⁻¹ := by
  obtain ⟨d,L,_,hL,act⟩ := slotTensorOrbit (k+1) T w Y C D orbit
  let M := tensorMatrix (k+1) (scaledFamily L)
  let h := w
  let Z := Y
  let W := fun r => equationSpace ℂ (F r)
  have stable := stop.mono fun r hs =>
    cleared_stable hL (W r) hs.2.2.2.2.2.1
  have close := stop.mono fun _ hs => hs.2.2.2.1
  have near := node_section M h Z _ _ act f a (continuousRationalFunctional ℂ c)
    b ha hb read B n m W hn (stop.mono fun _ hs => ⟨hs.1,hs.2.1⟩) stable close
  obtain ⟨s,hs,_⟩ := act v₁
  obtain ⟨t,ht,_⟩ := act v₂
  have pair : LinearIndependent ℂ ![orbitMap M s h, orbitMap M t h] := by
    have hp := hi
    rw [hs,ht] at hp
    exact hp
  filter_upwards [near,stable,close,hn.eventually
    (eventually_two_images (h := h) (orbitMap M s) (orbitMap M t) pair)] with r cut inv dist dim
  exact ⟨dim (W r) (fun x hx => inv x hx s) (fun x hx => inv x hx t) dist,
    rational_section_rank (F r) c cut.1, cut.2⟩

theorem slotSampleCut (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ))
    (w : (Fin (k+1) → Fin d) → ℂ) (Y : (ι → ℂ) → (Fin (k+1) → Fin d) → ℂ) (C : ℝ) (s : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ, Y z =
      (tensorMatrix (k+1) (T.map (eval₂Hom (Rat.castHom ℂ) u))).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^s)
    (f : MvPolynomial ι F) (a : ι → F) (c : (Fin (k+1) → Fin d) → ℚ)
    (b : ℂ) (ha : eval₂Hom σ (σ ∘ a) f ≠ 0) (hb : b ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (Y z) =
      b * eval₂Hom σ z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![Y v₁, Y v₂])
    {p : ℕ} {n m deg : ℕ → ℕ} (initial : Set ((Fin (k+1) → Fin d) → ℤ)) (H : ℕ → Set ((Fin (k+1) → Fin d) → ℤ))
    (hn : Tendsto n atTop atTop) (scale : PaperScale m deg)
    (stop : ∀ᶠ r in atTop, SlotStoppedAt (k+1) T w p (n r) (deg r) (m r) initial (H r))
    (A : (Fin (k+1) → Fin d) → MvPolynomial ι F)
    (transform : ∀ z, tensorAction (k+1) (D * K.map (eval₂Hom σ z))
      (fun w => eval₂Hom σ z (A w)) = (K.map (eval₂Hom σ z)).det ^ (k+1) •
        (Y z - (eval₂Hom σ z f / eval₂Hom σ (σ ∘ a) f) • Y (σ ∘ a)))
    (B : ℕ) (t : ℝ) :
    ∀ᶠ r in atTop,
      let W := equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      W ≠ ⊥ ∧ finrank ℚ W < finrank ℚ (equationSpace ℚ (H r)) ∧
      ∀ z : ι → ℂ, ‖z‖ ≤ (m r:ℝ)^B →
        Metric.infDist (WithLp.toLp 2 (tensorAction (k+1) (D * K.map (eval₂Hom σ z))
          (fun w => eval₂Hom σ z (A w))) :
            EuclideanSpace ℂ (Fin (k+1) → Fin d)) (complexSpace W : Set _) ≤
          (2:ℝ)^(-(((m r:ℝ)*(deg r:ℝ)^(2*exponent d (k+1)))*smoothR (m r)^t)) := by
  obtain ⟨u,hB,hpow⟩ := nodePower K σ (k+1) B
  rw [complex_at] at ha
  have hcut := slotOrbitCut k T w Y C s orbit (MvPolynomial.map σ f)
    (σ ∘ a) c b ha hb (fun z => (read z).trans (by rw [complex_at])) v₁ v₂ hi
    n m deg initial H hn stop u
  filter_upwards [hcut, scale.m_top.eventually hpow, cutScale scale d (k+1) t,
    scale.m_top.eventually (cutDistance_eventually d (k+1)),
    scale.m_top.eventually (eventually_ge_atTop 1)] with r h hp hscale hdist hm
  refine ⟨cut_ne_bot (H r) c h.1,h.2.1,?_⟩
  intro z hz
  obtain ⟨y,hy,err⟩ := h.2.2 z _ (hz.trans (pow_le_pow_right₀
    (by exact_mod_cast hm : (1:ℝ) ≤ m r) hB)) (hp z hz)
  rw [transform, complex_at σ z f, complex_at σ (σ ∘ a) f]
  apply le_trans _ hscale
  exact hdist (H r) c hy err

#print axioms slotTensorOrbit
#print axioms slotOrbitCut
#print axioms slotSampleCut
end Q484.MixedSlots
