import Q484.Readout.JetConvolution
import Q484.Smooth.RoundIdeal

namespace Q484.Readout
open Q484.Smooth
attribute [local instance] Q484.Readout.jetAntidiagonal
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {d : ℕ}

def JetClears (I J : Ideal (𝓞 F)) (n B : ℕ) (a : (Fin d → ℕ) → F) : Prop :=
  ∀ k, (∑ i, k i) ≤ B → IdealClears (I ^ n * J ^ (∑ i, k i)) (a k)

theorem JetClears.mul {I J : Ideal (𝓞 F)} {n m B : ℕ}
    {a b : (Fin d → ℕ) → F} (ha : JetClears I J n B a) (hb : JetClears I J m B b) :
    JetClears I J (n + m) B (jetConvolution a b) := by
  intro k hk
  unfold jetConvolution
  apply IdealClears.sum
  intro ij hij
  have he : (∑ i, k i) = (∑ i, ij.1 i) + ∑ i, ij.2 i := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [he] at hk
  rw [he, pow_add, pow_add, mul_mul_mul_comm]
  exact (ha ij.1 ((Nat.le_add_right _ _).trans hk)).mul
    (hb ij.2 ((Nat.le_add_left _ _).trans hk))

theorem JetClears.one (I J : Ideal (𝓞 F)) (B : ℕ) :
    JetClears I J 0 B (fun k : Fin d → ℕ => if k = 0 then (1 : F) else 0) := by
  intro k _ x _
  by_cases h : k = 0
  · exact ⟨x, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

end Q484.Readout


