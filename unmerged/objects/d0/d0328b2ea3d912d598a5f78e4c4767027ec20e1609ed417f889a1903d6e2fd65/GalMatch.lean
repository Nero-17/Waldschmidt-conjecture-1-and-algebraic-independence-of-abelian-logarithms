import Mathlib
open scoped NumberField
namespace Q484.Height

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra L ℂ]

def GalMatch (g : L ≃ₐ[K] L) (x y : ℂ) : Prop :=
  ∃ t : L, algebraMap L ℂ t = x ∧ algebraMap L ℂ (g t) = y

namespace GalMatch
variable (g : L ≃ₐ[K] L)

theorem of_map (t : L) : GalMatch g (algebraMap L ℂ t) (algebraMap L ℂ (g t)) :=
  ⟨t,rfl,rfl⟩

theorem zero : GalMatch g 0 0 := ⟨0,map_zero _,by rw [map_zero,map_zero]⟩
theorem one : GalMatch g 1 1 := ⟨1,map_one _,by rw [map_one,map_one]⟩
theorem natCast (n : ℕ) : GalMatch g n n :=
  ⟨n,map_natCast _ _,by rw [map_natCast,map_natCast]⟩
theorem intCast (n : ℤ) : GalMatch g n n :=
  ⟨n,map_intCast _ _,by rw [map_intCast,map_intCast]⟩
theorem two : GalMatch g 2 2 := by simpa using natCast g 2

variable {g} {x x' y y' : ℂ}

theorem eq_iff (hx : GalMatch g x x') (hy : GalMatch g y y') : x = y ↔ x' = y' := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  simp only [(algebraMap L ℂ).injective.eq_iff, g.injective.eq_iff]

theorem zero_iff (hx : GalMatch g x x') : x = 0 ↔ x' = 0 := hx.eq_iff (zero g)

theorem symm (hx : GalMatch g x x') : GalMatch g.symm x' x := by
  obtain ⟨a,rfl,rfl⟩ := hx
  exact ⟨g a,rfl,by rw [AlgEquiv.symm_apply_apply]⟩

theorem neg (hx : GalMatch g x x') : GalMatch g (-x) (-x') := by
  obtain ⟨a,rfl,rfl⟩ := hx
  exact ⟨-a,map_neg _ _,by rw [map_neg,map_neg]⟩

theorem inv (hx : GalMatch g x x') : GalMatch g x⁻¹ x'⁻¹ := by
  obtain ⟨a,rfl,rfl⟩ := hx
  exact ⟨a⁻¹,map_inv₀ _ _,by rw [map_inv₀,map_inv₀]⟩

theorem pow (hx : GalMatch g x x') (n : ℕ) : GalMatch g (x^n) (x'^n) := by
  obtain ⟨a,rfl,rfl⟩ := hx
  exact ⟨a^n,map_pow _ _ _,by rw [map_pow,map_pow]⟩

theorem add (hx : GalMatch g x x') (hy : GalMatch g y y') :
    GalMatch g (x + y) (x' + y') := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨a + b,by simp,by simp⟩

theorem sub (hx : GalMatch g x x') (hy : GalMatch g y y') :
    GalMatch g (x - y) (x' - y') := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨a - b,by simp,by simp⟩

theorem mul (hx : GalMatch g x x') (hy : GalMatch g y y') :
    GalMatch g (x * y) (x' * y') := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨a * b,by simp,by simp⟩

theorem div (hx : GalMatch g x x') (hy : GalMatch g y y') :
    GalMatch g (x / y) (x' / y') := by
  obtain ⟨a,rfl,rfl⟩ := hx
  obtain ⟨b,rfl,rfl⟩ := hy
  exact ⟨a / b,by simp,by simp⟩

end GalMatch

end Q484.Height
