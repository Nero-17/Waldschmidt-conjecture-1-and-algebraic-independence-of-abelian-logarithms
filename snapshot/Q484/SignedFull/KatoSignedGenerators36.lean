import Q484.SignedFull.KatoPTGenerator36
import Q484.Signed.SprungLocal
import Q484.Signed.ElementaryCharacteristic
import Q484.Signed.CharacteristicUnique

namespace Q484.Signed
open scoped Classical
attribute [local instance] lambdaNormalization

theorem katoSignedGenerators36 {p : ℕ} [Fact p.Prime]
    {M D N : Type*} {S : Fin 2 → Type*}
    [AddCommGroup M] [Module (PowerSeries ℤ_[p]) M] [Module.IsTorsionFree (PowerSeries ℤ_[p]) M]
    [AddCommGroup D] [Module (PowerSeries ℤ_[p]) D]
    [AddCommGroup N] [Module (PowerSeries ℤ_[p]) N]
    [∀ i, AddCommGroup (S i)] [∀ i, Module (PowerSeries ℤ_[p]) (S i)]
    (rank : Module.rank (PowerSeries ℤ_[p]) M = 1) (κ : M)
    (loc : M →ₗ[PowerSeries ℤ_[p]] D)
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (surj : ∀ i, Function.Surjective (col i))
    (k : ∀ i, S i →ₗ[PowerSeries ℤ_[p]] N)
    (pt : ∀ i, ∃ j : (D ⧸ LinearMap.ker (col i)) →ₗ[PowerSeries ℤ_[p]] S i,
      Function.Exact ((LinearMap.ker (col i)).mkQ.comp loc) j ∧
      Function.Exact j (k i) ∧ Function.Surjective (k i))
    (nz : ∀ i, col i (loc κ) ≠ 0)
    {h g : PowerSeries ℤ_[p]}
    (lenH : HasElementaryCharacteristic (M ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (lenG : HasElementaryCharacteristic N g) :
    ∃ ξ : Fin 2 → PowerSeries ℤ_[p], ∀ i, IsLocalCharacteristic (S i) (ξ i) ∧
      col i (loc κ) * g = ξ i * h ∧
      ∀ t, IsLocalCharacteristic (S i) t → Associated (col i (loc κ) * g) (t * h) := by
  have build (i : Fin 2) : ∃ t, IsLocalCharacteristic (S i) t ∧ col i (loc κ) * g = t * h := by
    obtain ⟨j,hj,hk,hs⟩ := pt i
    obtain ⟨J,hJ,hK⟩ := sprung_transport loc (col i) (surj i) j (k i) hj hk
    exact katoPTGenerator36 rank ((col i).comp loc) J (k i) hJ hK hs κ (nz i) lenH.toLocal lenG.toLocal
  choose ξ hξ using build
  refine ⟨ξ, fun i => ⟨(hξ i).1, (hξ i).2, ?_⟩⟩
  intro t ht
  rw [(hξ i).2]
  obtain ⟨u,hu⟩ := (hξ i).1.associated ht
  exact ⟨u, by rw [mul_right_comm, hu]⟩

#print axioms katoSignedGenerators36
end Q484.Signed
