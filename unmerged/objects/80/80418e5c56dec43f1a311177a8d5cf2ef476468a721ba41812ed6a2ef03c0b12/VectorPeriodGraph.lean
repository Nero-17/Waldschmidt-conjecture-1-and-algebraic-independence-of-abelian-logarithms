import Mathlib

namespace Q484.Height.VectorPeriodGraph
noncomputable section
variable (Λ η : ℤ × ℤ →+ ℂ)
abbrev Space := (ℂ × ℂ) ⧸ (Λ.prod η).range
def expV : ℂ × ℂ →+ Space Λ η := QuotientAddGroup.mk' (Λ.prod η).range

theorem period (z t : ℂ) : expV Λ η (z,t) = 0 ↔ ∃ a, Λ a = z ∧ η a = t := by
  change QuotientAddGroup.mk (s := (Λ.prod η).range) (z,t) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (∃ a, (Λ a,η a) = (z,t)) ↔ _
  simp

theorem vertical (inj : Function.Injective Λ) (c : ℂ)
    (h : expV Λ η (0,c) = 0) : c = 0 := by
  obtain ⟨a,ha,hc⟩ := (period Λ η 0 c).mp h
  rw [← hc,inj (ha.trans (map_zero Λ).symm),map_zero]

theorem vertical_injective (inj : Function.Injective Λ) :
    Function.Injective (fun c : ℂ => expV Λ η (0,c)) := by
  intro c d h
  apply sub_eq_zero.mp
  apply vertical Λ η inj
  have e : ((0,c-d) : ℂ × ℂ) = (0,c) - (0,d) := by simp
  rw [e,map_sub,show expV Λ η (0,c) = expV Λ η (0,d) from h,sub_self]

variable {A : Type} [AddCommGroup A] (u : ℂ →+ A)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
include exactness in
def projection : Space Λ η →+ A :=
  QuotientAddGroup.lift (Λ.prod η).range (u.comp (AddMonoidHom.fst ℂ ℂ)) (by
    rintro _ ⟨a,rfl⟩
    exact (exactness (Λ a)).mpr ⟨a,rfl⟩)

theorem project_exp (z t : ℂ) : projection Λ η u exactness (expV Λ η (z,t)) = u z := rfl

theorem project_kernel (x : Space Λ η) :
    projection Λ η u exactness x = 0 ↔ ∃ c, expV Λ η (0,c) = x := by
  constructor
  · obtain ⟨⟨z,t⟩,rfl⟩ := QuotientAddGroup.mk'_surjective (Λ.prod η).range x
    change u z = 0 → ∃ c, expV Λ η (0,c) = expV Λ η (z,t)
    intro h
    obtain ⟨a,rfl⟩ := (exactness z).mp h
    refine ⟨t-η a,?_⟩
    have e : ((0,t-η a) : ℂ × ℂ) = (Λ a,t) - (Λ a,η a) := by ext <;> simp
    rw [e,map_sub,(period Λ η _ _).mpr ⟨a,rfl,rfl⟩,sub_zero]
  · rintro ⟨c,rfl⟩
    rw [project_exp,map_zero]

#print axioms project_kernel
#print axioms vertical_injective
end
end Q484.Height.VectorPeriodGraph
