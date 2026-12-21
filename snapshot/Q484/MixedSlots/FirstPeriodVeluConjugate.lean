import Mathlib

namespace Q484.MixedSlots
variable {D V G T : Type*} [AddCommGroup D] [AddCommGroup V]
  [AddCommGroup G] [AddCommGroup T]

theorem firstPeriodVeluConjugate (ga : D ≃+ G) (gb : V ≃+ T) (u : D →+ V) :
    ∃ φ : G →+ T, (∀ z, φ (ga z) = gb (u z)) ∧
      φ.ker = u.ker.map ga.toAddMonoidHom ∧
      ∀ ψ : G →+ T, (∀ z, ψ (ga z) = gb (u z)) → ψ = φ := by
  let φ := gb.toAddMonoidHom.comp (u.comp ga.symm.toAddMonoidHom)
  have h (z : D) : φ (ga z) = gb (u z) := by simp [φ]
  refine ⟨φ,h,?_,?_⟩
  · ext x
    obtain ⟨z,rfl⟩ := ga.surjective x
    rw [AddMonoidHom.mem_ker,h]
    constructor
    · intro hz
      exact ⟨z,AddMonoidHom.mem_ker.mpr (gb.injective (hz.trans (map_zero gb).symm)),rfl⟩
    · rintro ⟨w,hw,he⟩
      have eq : w = z := ga.injective he
      rw [← eq, AddMonoidHom.mem_ker.mp hw, map_zero]
  · intro ψ hψ
    apply AddMonoidHom.ext
    intro x
    obtain ⟨z,rfl⟩ := ga.surjective x
    exact (hψ z).trans (h z).symm

theorem firstPeriodVeluConjugateCoords {K : Type*} (ga : D ≃+ G) (gb : V ≃+ T)
    (u : D →+ V) (H : AddSubgroup G) (X Y : G → K) (point : K → K → T)
    (φ : G →+ T) (h : ∀ z, φ (ga z) = gb (u z))
    (ker : φ.ker = H) (coord : ∀ x, x ∉ H → φ x = point (X x) (Y x)) :
    u.ker = H.comap ga.toAddMonoidHom ∧
      ∀ z, z ∉ u.ker → gb (u z) = point (X (ga z)) (Y (ga z)) := by
  have hk (z : D) : z ∈ u.ker ↔ ga z ∈ H := by
    rw [← ker, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, h]
    exact ⟨fun he => by rw [he,map_zero],fun he => gb.injective (he.trans (map_zero gb).symm)⟩
  refine ⟨AddSubgroup.ext hk,fun z hz => ?_⟩
  exact (h z).symm.trans (coord _ (fun hm => hz ((hk z).mpr hm)))

#print axioms firstPeriodVeluConjugate
#print axioms firstPeriodVeluConjugateCoords
end Q484.MixedSlots
