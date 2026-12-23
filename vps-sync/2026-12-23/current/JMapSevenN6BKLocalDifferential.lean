import JMapSevenN6Cutoff
import JMapSevenN6PowerLevi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic

namespace Q484.Projection
noncomputable section
open Complex
open scoped ContDiff
set_option maxHeartbeats 2200000
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def n6BKPartial (w : V) (u : V → ℂ) (x : V) : ℂ :=
  2⁻¹ * (fderiv ℝ u x w - I * fderiv ℝ u x (I • w))

def n6BKWeight (w : V) (φ : V → ℝ) (x : V) : ℂ :=
  2⁻¹ * ((fderiv ℝ φ x w : ℂ) - I * (fderiv ℝ φ x (I • w) : ℂ))

def n6BKAdj (φ : V → ℝ) (w : V) (u : V → ℂ) (x : V) : ℂ :=
  -n6BKPartial w u x + n6BKWeight w φ x * u x

def n6BKHess (φ : V → ℝ) (x v w : V) : ℂ :=
  let H := fderiv ℝ (fderiv ℝ φ) x
  ((H v w : ℂ) + (H (I • v) (I • w) : ℂ) +
    I * ((H (I • v) w : ℂ) - (H v (I • w) : ℂ))) / 4

private theorem bkBar (u : V → ℂ) (x v : V) :
    n6Dbar u x v = (2:ℂ)⁻¹ * (fderiv ℝ u x v + I * fderiv ℝ u x (I • v)) := by
  change (2:ℝ)⁻¹ • (fderiv ℝ u x v + I * fderiv ℝ u x (I • v)) = _
  rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]

private theorem bkDir {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : V → F} {x : V} (hu : ContDiffAt ℝ 2 u x) (v : V) :
    HasFDerivAt (fun y => fderiv ℝ u y v) ((fderiv ℝ (fderiv ℝ u) x).flip v) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
  exact (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp x
    (h.differentiableAt (by norm_num)).hasFDerivAt

private theorem bkRealDir {φ : V → ℝ} {x : V} (hφ : ContDiffAt ℝ 2 φ x) (w : V) :
    HasFDerivAt (fun y => (fderiv ℝ φ y w : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ (fderiv ℝ φ) x).flip w)) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x (bkDir hφ w)

private theorem bkAdjDeriv {φ : V → ℝ} {u : V → ℂ} {x : V}
    (hφ : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x) (w z : V) :
    let H := fderiv ℝ (fderiv ℝ φ) x
    let U := fderiv ℝ (fderiv ℝ u) x
    fderiv ℝ (n6BKAdj φ w u) x z =
      -(2⁻¹ * (U z w - I * U z (I • w))) +
      (n6BKWeight w φ x * fderiv ℝ u x z +
        u x * (2⁻¹ * ((H z w : ℂ) - I * (H z (I • w) : ℂ)))) := by
  have hp := ((bkDir hu w).sub ((bkDir hu (I • w)).const_mul I)).const_mul ((2:ℂ)⁻¹)
  have hq := ((bkRealDir hφ w).sub ((bkRealDir hφ (I • w)).const_mul I)).const_mul ((2:ℂ)⁻¹)
  have h := hp.neg.add (hq.mul (hu.differentiableAt (by norm_num)).hasFDerivAt)
  exact congrArg (fun L : V →L[ℝ] ℂ => L z) h.fderiv

private theorem bkBarDeriv {u : V → ℂ} {x : V} (hu : ContDiffAt ℝ 2 u x) (v z : V) :
    let U := fderiv ℝ (fderiv ℝ u) x
    fderiv ℝ (fun y => n6Dbar u y v) x z =
      2⁻¹ * (U z v + I * U z (I • v)) := by
  simp_rw [bkBar]
  have h := ((bkDir hu v).add ((bkDir hu (I • v)).const_mul I)).const_mul ((2:ℂ)⁻¹)
  exact congrArg (fun L : V →L[ℝ] ℂ => L z) h.fderiv

private theorem bkComm {φ : V → ℝ} {u : V → ℂ} {x : V}
    (hφ : ContDiffAt ℝ 2 φ x) (hu : ContDiffAt ℝ 2 u x) (v w : V) :
    n6Dbar (n6BKAdj φ w u) x v - n6BKAdj φ w (fun y => n6Dbar u y v) x =
      n6BKHess φ x v w * u x := by
  have sym := hu.isSymmSndFDerivAt (by simp)
  rw [bkBar, bkAdjDeriv hφ hu, bkAdjDeriv hφ hu]
  unfold n6BKAdj n6BKPartial
  rw [bkBarDeriv hu, bkBarDeriv hu]
  simp only [n6BKHess, bkBar u x v]
  rw [sym w v, sym w (I • v), sym (I • w) v, sym (I • w) (I • v)]
  linear_combination (-((fderiv ℝ (fderiv ℝ φ) x (I • v) (I • w) : ℂ) * u x) / 4) *
    Complex.I_sq

theorem n6BKLocalDifferential (a : V → ℝ) (u : V → ℂ) (M : ℕ) (x : V)
    (ha : 0 < a x) (hs : ContDiffAt ℝ 2 a x) (hu : ContDiffAt ℝ 2 u x) :
    let φ := n6FramePotential (fun y => a y ^ M)
    (∀ v w, n6Dbar (n6BKAdj φ w u) x v - n6BKAdj φ w (fun y => n6Dbar u y v) x =
      n6BKHess φ x v w * u x) ∧
    (∀ v, n6Dbar (n6BKAdj φ v u) x v - n6BKAdj φ v (fun y => n6Dbar u y v) x =
      (((M:ℝ) * n6FrameLevi a x v : ℝ) : ℂ) * u x) := by
  intro φ
  have hφ : ContDiffAt ℝ 2 φ x :=
    (((hs.pow M).pow 2).log (pow_ne_zero 2 (pow_ne_zero M ha.ne'))).neg
  refine ⟨bkComm hφ hu, fun v => ?_⟩
  rw [bkComm hφ hu, ← n6FrameLevi_pow a M x v]
  have sym := hφ.isSymmSndFDerivAt (by simp)
  change n6BKHess φ x v v * u x =
    (((fderiv ℝ (fderiv ℝ φ) x v v + fderiv ℝ (fderiv ℝ φ) x (I • v) (I • v)) / 4 : ℝ) : ℂ) * u x
  simp [n6BKHess, sym (I • v) v]

#print axioms n6BKLocalDifferential
end
end Q484.Projection
