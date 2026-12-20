import Mathlib
namespace Q484.HeightFull
variable {G : Type*} [AddCommGroup G] (π : ℂ →+ G)

def rankMilneLattice : Subring ℂ where
  carrier := {a | ∀ z, π z = 0 → π (a*z) = 0}
  zero_mem' := by intro z _; rw [zero_mul,map_zero]
  one_mem' := by intro z hz; rwa [one_mul]
  add_mem' := by
    intro a b ha hb z hz
    rw [add_mul,map_add,ha z hz,hb z hz,zero_add]
  neg_mem' := by
    intro a ha z hz
    rw [neg_mul,map_neg,ha z hz,neg_zero]
  mul_mem' := by
    intro a b ha hb z hz
    rw [mul_assoc]
    exact ha _ (hb z hz)

theorem rankMilneLattice_mem (a : ℂ) (f : G →+ G)
    (hf : ∀ z, π (a*z) = f (π z)) : a ∈ rankMilneLattice π := by
  intro z hz
  rw [hf,hz,map_zero]

theorem rankMilneLattice_span (ω₁ ω₂ : ℂ)
    (h : ∀ z, π z = 0 ↔ ∃ i j : ℤ, z = (i:ℂ)*ω₁ + (j:ℂ)*ω₂)
    (h₁ : ω₁ ≠ 0) (a : ℂ) (ha : a ∈ rankMilneLattice π) :
    ∃ i j : ℤ, a = (i:ℂ) + (j:ℂ)*(ω₂/ω₁) := by
  have hπ : π ω₁ = 0 := (h ω₁).mpr ⟨1,0,by simp⟩
  have hm : π (a*ω₁) = 0 := ha ω₁ hπ
  obtain ⟨i,j,he⟩ := (h _).mp hm
  refine ⟨i,j,?_⟩
  apply mul_right_cancel₀ h₁
  rw [he,add_mul,mul_assoc,div_mul_cancel₀ _ h₁]

#print axioms rankMilneLattice_mem
#print axioms rankMilneLattice_span
end Q484.HeightFull
