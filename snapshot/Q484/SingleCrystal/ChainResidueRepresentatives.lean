import Q484.SingleCrystal.ChainResidueReps
import Q484.SingleCrystal.ChainResidueDomain
import Q484.SingleCrystal.ChainResidueTranslate

namespace Q484.Height.FW
open Set

theorem chainResidueRepresentatives {P : Periods} {U : Finset ℂ} {H : ℂ → ℂ}
    (pair : ∀ x ∈ U, ∀ y ∈ U, ∀ k, x-y = period P k → x=y)
    (per : ∀ k x, offMarks P U x → H (x + period P k) = H x) :
    ∃ a b : ℝ, ∃ V : Finset ℂ,
      (∑ x ∈ U, res H x) = (∑ x ∈ V, res H x) ∧
      (∀ x ∈ V, x ∈ residueDomain P a b) ∧
      ∀ z, (residueCoord P z).1 ∈ Icc a (a+1) → (residueCoord P z).2 ∈ Icc b (b+1) →
        z ∉ V → offMarks P U z := by
  classical
  obtain ⟨a,b,rep,avoid⟩ := chainResidueReps P U
  choose! k hk using fun x hx => (rep x hx).exists
  let t := fun x => x + period P (k x)
  have inj : Set.InjOn t ↑U := by
    intro x hx y hy e
    apply pair x hx y hy (k y - k x)
    have sub : period P (k y - k x) = period P (k y) - period P (k x) := by
      simp only [period,Prod.fst_sub,Prod.snd_sub,Int.cast_sub]
      ring
    rw [sub]
    change x + period P (k x) = y + period P (k y) at e
    linear_combination e
  refine ⟨a,b,U.image t,?_,?_,?_⟩
  · rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl fun x hx => (chainResidueTranslate pair per x hx (k x)).symm
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact hk x hx
  · intro z hz₁ hz₂ hn x hx j e
    have he : z = x + period P j := by rw [← e]; abel
    subst z
    obtain ⟨l₁,u₁,l₂,u₂⟩ := avoid x hx j
    have ej : j = k x := (rep x hx).unique
      ⟨⟨lt_of_le_of_ne hz₁.1 (Ne.symm l₁),lt_of_le_of_ne hz₁.2 u₁⟩,
       ⟨lt_of_le_of_ne hz₂.1 (Ne.symm l₂),lt_of_le_of_ne hz₂.2 u₂⟩⟩ (hk x hx)
    apply hn
    rw [ej]
    exact Finset.mem_image_of_mem t hx

#print axioms chainResidueRepresentatives
end Q484.Height.FW
