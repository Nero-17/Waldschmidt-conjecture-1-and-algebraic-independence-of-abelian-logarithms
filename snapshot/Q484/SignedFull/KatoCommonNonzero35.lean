import Q484.SignedFull.KatoStrictTorsion32

namespace Q484.Signed
open PowerSeries

theorem katoCommonNonzero35 {p : ℕ} [Fact p.Prime]
    {G D T L : Type*} [AddCommGroup G] [AddCommGroup D] [AddCommGroup T] [Field L]
    [Module (PowerSeries ℤ_[p]) G] [Module (PowerSeries ℤ_[p]) D]
    (loc : G →ₗ[PowerSeries ℤ_[p]] D)
    (col : Fin 2 → D →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (ι : D →+ T) (rationalCol : Fin 2 → T →+ PowerSeries L)
    (φ : ℤ_[p] →+* L) (hφ : Function.Injective φ)
    (compat : ∀ i x, rationalCol i (ι x) = PowerSeries.map φ (col i x))
    {κ : G} {r : ℕ} {z : T} (clear : ι (loc κ) = (p ^ r : ℕ) • z)
    {h : PowerSeries ℤ_[p]}
    (lenH : HasElementaryCharacteristic (G ⧸ (PowerSeries ℤ_[p]) ∙ κ) h)
    (image : ∀ i, ∃ x, col i (loc x) ≠ 0) :
    ∀ i, col i (loc κ) ≠ 0 ∧ rationalCol i z ≠ 0 := by
  intro i
  obtain ⟨x,hx⟩ := image i
  let S := (PowerSeries ℤ_[p]) ∙ κ
  have tor : Module.IsTorsion (PowerSeries ℤ_[p]) (G ⧸ S) := katoStrictTorsion32 lenH
  obtain ⟨a,ha⟩ := @tor (S.mkQ x)
  have hm : a.val • x ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ (a.val • x) = 0
    rw [map_smul]
    exact ha
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hm
  have hk : col i (loc κ) ≠ 0 := by
    intro hz
    have he := congrArg (fun t => col i (loc t)) hb
    change col i (loc (b • κ)) = col i (loc (a.val • x)) at he
    rw [map_smul, map_smul, map_smul, map_smul, hz, smul_zero, smul_eq_mul] at he
    exact mul_ne_zero (nonZeroDivisors.ne_zero a.property) hx he.symm
  refine ⟨hk, ?_⟩
  intro hz
  have he := compat i (loc κ)
  rw [clear, map_nsmul, hz, smul_zero] at he
  apply hk
  apply PowerSeries.ext
  intro n
  apply hφ
  simpa only [PowerSeries.coeff_map, map_zero] using
    congrArg (PowerSeries.coeff n) he.symm

#print axioms katoCommonNonzero35
end Q484.Signed
