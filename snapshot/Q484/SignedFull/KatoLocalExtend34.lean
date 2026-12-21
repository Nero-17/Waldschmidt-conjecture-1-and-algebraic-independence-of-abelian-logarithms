import Q484.SignedFull.KatoUniqueProjected32
import Q484.SignedFull.KatoLocalActual27
namespace Q484.Signed
open scoped TensorProduct
set_option maxHeartbeats 2400000

theorem katoLocalExtend34 {p : ℕ} [Fact p.Prime] {D U H V : Type}
    [AddCommGroup D] [AddCommGroup U] [AddCommGroup H] [AddCommGroup V]
    [Module ℤ_[p] D] [Module ℤ_[p] U] [Module ℤ_[p] H] [Module ℤ_[p] V]
    [Module ℚ_[p] H] [Module ℚ_[p] V]
    [Module (PowerSeries ℤ_[p]) D] [Module (PowerSeries ℤ_[p]) U]
    [Module (PowerSeries ℤ_[p]) H] [Module (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) U]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) H]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) V]
    [IsScalarTower ℤ_[p] ℚ_[p] H] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (f : D →ₗ[PowerSeries ℤ_[p]] H) (g : U →ₗ[PowerSeries ℤ_[p]] V)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) f]
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) g]
    (loc : D →ₗ[PowerSeries ℤ_[p]] U) :
    ∃! l : H →ₗ[ℚ_[p]] V, ∀ x, g (loc x) = l (f x) := by
  obtain ⟨e,he⟩ := katoTensorLocate28 (p := p) f
  obtain ⟨i,hi⟩ := katoTensorLocate28 (p := p) g
  let r := (loc.restrictScalars ℤ_[p]).baseChange ℚ_[p]
  let l := i.toLinearMap.comp (r.comp e.symm.toLinearMap)
  have h (x : D) : g (loc x) = l (f x) := by
    change g (loc x) = i (r (e.symm (f x)))
    rw [← he, e.symm_apply_apply]
    exact (hi (loc x)).symm
  exact ⟨l,h,fun y hy => katoAgree29 (p := p) f y l (fun x => (hy x).symm.trans (h x))⟩

theorem katoLocalAverage34 {p : ℕ} [Fact p.Prime] {D U H V T : Type}
    [AddCommGroup D] [AddCommGroup U] [AddCommGroup H] [AddCommGroup V] [AddCommGroup T]
    [Module (PowerSeries ℤ_[p]) U] [Module (PowerSeries ℤ_[p]) V]
    [Module ℚ_[p] H] [Module ℚ_[p] V] [Module ℚ_[p] T]
    (g : U →ₗ[PowerSeries ℤ_[p]] V)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) g]
    (f : D →+ H) (C : U →+ D) (cor : V →ₗ[ℚ_[p]] H)
    (hc : ∀ b, cor (g b) = f (C b))
    (l : H →ₗ[ℚ_[p]] T) (j : V →ₗ[ℚ_[p]] T)
    (sq : ∀ b, l (f (C b)) = j (g b)) (v : V) :
    l (((↑(p-1) : ℚ_[p])⁻¹) • cor v) = ((↑(p-1) : ℚ_[p])⁻¹) • j v := by
  have eq : l.comp cor = j := katoAgree29 (p := p) g (l.comp cor) j
    (fun b => by rw [LinearMap.comp_apply, hc, sq])
  rw [map_smul, ← eq, LinearMap.comp_apply]

#print axioms katoLocalExtend34
#print axioms katoLocalAverage34
end Q484.Signed
