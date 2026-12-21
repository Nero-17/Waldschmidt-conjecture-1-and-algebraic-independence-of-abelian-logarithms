import JEnd48KerPerm
import JEnd48Orbit

namespace Q484.End48
open Module

theorem local_first_injective {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W]
    (T : V ≃ₗ[ZMod 2] V) (hT : T ^ 5 = 1)
    (htrace : ∀ x, x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0)
    (p : V →ₗ[ZMod 2] W) (stable : ∀ x, p x = 0 → p (T x) = 0)
    (hdim : finrank (ZMod 2) V = 4) (hp : p ≠ 0) :
    Function.Injective p := by
  classical
  have fix : ∀ x, T x = x ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      have hdouble : x + x = 0 := by
        simpa only [add_smul, one_smul, zero_smul] using
          congrArg (fun a : ZMod 2 => a • x) (show (1 : ZMod 2) + 1 = 0 by decide)
      simpa only [hx, hdouble, zero_add] using htrace x
    · rintro rfl
      exact map_zero T
  obtain ⟨f, hf, hf0⟩ := kerPerm T hT p stable fix
  letI := Fintype.ofEquiv _
    (Module.finBasis (ZMod 2) (LinearMap.ker p)).equivFun.toEquiv.symm
  have hcard := orbit_five_mod f 0 hf hf0
  have hsize := Fintype.card_congr
    (Module.finBasis (ZMod 2) (LinearMap.ker p)).equivFun.toEquiv
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hsize
  rw [hsize] at hcard
  have hlt : finrank (ZMod 2) (LinearMap.ker p) < 4 := by
    have hsum := p.finrank_range_add_finrank_ker
    have hn : finrank (ZMod 2) (LinearMap.range p) ≠ 0 := by
      intro hz
      exact hp (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz))
    omega
  have hz : finrank (ZMod 2) (LinearMap.ker p) = 0 := by
    generalize finrank (ZMod 2) (LinearMap.ker p) = n at hlt hcard ⊢
    interval_cases n <;> norm_num at *
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

#print axioms local_first_injective
end Q484.End48
