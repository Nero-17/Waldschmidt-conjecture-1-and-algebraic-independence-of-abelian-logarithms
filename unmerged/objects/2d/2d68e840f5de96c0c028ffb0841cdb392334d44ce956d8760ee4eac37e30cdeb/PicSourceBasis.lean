import Mathlib
namespace Q484.HeightFull
open scoped Classical
noncomputable section

variable {E : Type} [Zero E] {M : E → Type} [∀ a, AddCommGroup (M a)]
    [∀ a, Module ℂ (M a)] (away : ∀ a, a ≠ 0 → M a ≃ₗ[ℂ] ℂ)
    (near : M 0 ≃ₗ[ℂ] ℂ)

def picSourceBasis (a : E) : M a ≃ₗ[ℂ] ℂ :=
  if h : a = 0 then h.symm ▸ near else away a h

@[simp] theorem picSourceBasis_zero : picSourceBasis away near 0 = near := by
  simp [picSourceBasis]

@[simp] theorem picSourceBasis_ne (a : E) (ha : a ≠ 0) :
    picSourceBasis away near a = away a ha := by
  simp [picSourceBasis, ha]

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hd : Module.finrank ℂ V = 1) (v : V) (hv : v ≠ 0)

def picNormalizedBasis (hd : Module.finrank ℂ V = 1) (v : V) (hv : v ≠ 0) :
    V ≃ₗ[ℂ] ℂ :=
  let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by simpa using hd)
  e.trans (LinearEquiv.smulOfNeZero ℂ ℂ (e v) ((map_ne_zero_iff e e.injective).mpr hv)).symm

@[simp] theorem picNormalizedBasis_apply : picNormalizedBasis hd v hv v = 1 := by
  let e : V ≃ₗ[ℂ] ℂ := LinearEquiv.ofFinrankEq V ℂ (by simpa using hd)
  change (e v)⁻¹ * e v = 1
  exact inv_mul_cancel₀ ((map_ne_zero_iff e e.injective).mpr hv)

end
end Q484.HeightFull

