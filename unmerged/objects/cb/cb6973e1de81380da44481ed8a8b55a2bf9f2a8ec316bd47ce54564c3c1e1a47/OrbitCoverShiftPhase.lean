import Q484.Smooth.GlobalShiftIdeal
import Q484.Upper.ShiftChart
namespace Q484.Height
open Q484.Smooth Q484.Upper Q484.Arch
noncomputable section

variable {d N : ℕ} {G K : Type} [Group G] [Field K]
    (τ : K →+* ℂ) (χ : G → G →* Kˣ) (q : G → Fin d → ZMod N)
    (hq : Function.Bijective q) (hqmul : ∀ a b, q (a*b) = q a + q b)
    (hχ : ∀ a b, χ (a*b) = χ a * χ b)

include hqmul hχ in
theorem orbit_shift_phase (y : G) :
    ∃ φ : (Fin d → ℤ) →+ ℂ, ∀ a,
      Complex.exp (φ a) = τ (globalShiftChar χ q hq (fun i => (a i : ZMod N)) y : K) := by
  let f := fun a : Fin d → ℤ =>
    τ (globalShiftChar χ q hq (fun i => (a i : ZMod N)) y : K)
  have nz (a) : f a ≠ 0 := (map_ne_zero τ).mpr (Units.ne_zero _)
  have mul (a b) : f (a+b) = f a * f b := by
    let E := Equiv.ofBijective q hq
    let c := fun a : Fin d → ℤ => E.symm (fun i => (a i : ZMod N))
    have hc (x : Fin d → ℤ) : q (c x) = (fun i => (x i : ZMod N)) := E.apply_symm_apply _
    have eq : c (a+b) = c a * c b := by
      apply hq.injective
      rw [hc,hqmul,hc,hc]
      ext i
      simp
    change τ (χ (c (a+b)) y : K) = τ (χ (c a) y : K) * τ (χ (c b) y : K)
    rw [eq,hχ,MonoidHom.mul_apply,Units.val_mul,map_mul]
  let g : (Fin d → ℤ) →+ Additive ℂˣ :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (Units.mk0 (f a) (nz a)))
      (fun a b => Additive.toMul.injective (Units.ext (mul a b)))
  let c := fun i : Fin d => Complex.log (f (Pi.single i 1))
  let φ : (Fin d → ℤ) →+ ℂ := AddMonoidHom.mk'
    (fun a => ∑ i, (a i : ℂ) * c i)
    (by intro a b; simp [add_mul,Finset.sum_add_distrib])
  refine ⟨φ,fun a => ?_⟩
  have ha : ∑ i, a i • Pi.single i (1 : ℤ) = a := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have hg := congrArg g ha
  rw [map_sum] at hg
  simp only [map_zsmul] at hg
  have eq := congrArg (fun z : Additive ℂˣ => (z.toMul : ℂ)) hg
  change Complex.exp (∑ i, (a i : ℂ) * c i) = f a
  rw [Complex.exp_sum]
  simpa [g,c,Complex.exp_int_mul,Complex.exp_log (nz _),Units.val_zpow_eq_zpow_val]
    using eq

end
end Q484.Height
