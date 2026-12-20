import Mathlib
namespace Q484.HeightFull
open scoped PeriodPair

def RankMilneLatticeUnique : Prop :=
  ∀ L M : PeriodPair, L.g₂ = M.g₂ → L.g₃ = M.g₃ → (L.lattice : Set ℂ) = M.lattice

def RankMilneLatticeConjugate : Prop :=
  ∀ L : PeriodPair, ∃ M : PeriodPair, M.g₂ = star L.g₂ ∧ M.g₃ = star L.g₃ ∧
    ∀ z : ℂ, z ∈ M.lattice ↔ star z ∈ L.lattice

variable {K : Type} [Field K] (τ : K →+* ℂ) (σ : K ≃+* K)
  (hc : ∀ x, τ (σ x) = star (τ x)) (E : WeierstrassCurve.Affine K)
  (he : (E.map σ.toRingHom).toAffine = E)

include hc he in
theorem rankMilneRealCoefficients :
    (E.map τ).map (starRingEnd ℂ) = E.map τ := by
  have h : (starRingEnd ℂ).comp τ = τ.comp σ.toRingHom := by
    ext x
    exact (hc x).symm
  have eq : WeierstrassCurve.map E σ.toRingHom = E := he
  change (WeierstrassCurve.map E τ).map (starRingEnd ℂ) = WeierstrassCurve.map E τ
  rw [WeierstrassCurve.map_map,h,← WeierstrassCurve.map_map,eq]

include hc he in
theorem rankMilneRealLattice (unique : RankMilneLatticeUnique)
    (conj : RankMilneLatticeConjugate) (L : PeriodPair)
    (hg₂ : L.g₂ = (E.map τ).c₄/12) (hg₃ : L.g₃ = (E.map τ).c₆/216) :
    ∀ z : ℂ, z ∈ L.lattice → star z ∈ L.lattice := by
  obtain ⟨M,h₂,h₃,hm⟩ := conj L
  have real := rankMilneRealCoefficients τ σ hc E he
  have h4 := congrArg WeierstrassCurve.c₄ real
  have h6 := congrArg WeierstrassCurve.c₆ real
  rw [WeierstrassCurve.map_c₄] at h4
  rw [WeierstrassCurve.map_c₆] at h6
  have eq := unique M L (by
    rw [h₂,hg₂]
    change starRingEnd ℂ _ = _
    rw [map_div₀,h4,map_ofNat]) (by
    rw [h₃,hg₃]
    change starRingEnd ℂ _ = _
    rw [map_div₀,h6,map_ofNat])
  intro z hz
  apply (hm z).mp
  exact (show z ∈ (M.lattice : Set ℂ) from eq.symm ▸ (show z ∈ (L.lattice : Set ℂ) from hz))

#print axioms rankMilneRealLattice
end Q484.HeightFull
