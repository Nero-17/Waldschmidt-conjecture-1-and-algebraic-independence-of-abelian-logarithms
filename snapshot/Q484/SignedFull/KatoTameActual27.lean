import Q484.Signed.CyclotomicOpen

namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
variable (p : ℕ) [Fact p.Prime]

noncomputable def katoTameRoot27 : Ω :=
  (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω p).choose

theorem katoTameRoot27_spec : IsPrimitiveRoot (katoTameRoot27 p) p :=
  (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω p).choose_spec

noncomputable def katoTameActual27 : Γ₀ →* (ZMod p)ˣ :=
  (katoTameRoot27_spec p).autToPow ℚ

theorem katoTameActual27_iff (σ : Γ₀) (u : (ZMod p)ˣ) :
    katoTameActual27 p σ = u ↔ σ (katoTameRoot27 p) = katoTameRoot27 p ^ (u : ZMod p).val := by
  have h : katoTameRoot27 p ^ (katoTameActual27 p σ : ZMod p).val =
      σ (katoTameRoot27 p) := (katoTameRoot27_spec p).autToPow_spec ℚ σ
  constructor
  · rintro rfl
    exact h.symm
  · intro he
    apply Units.ext
    apply ZMod.val_injective
    exact (katoTameRoot27_spec p).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (h.trans he)

theorem katoTameActual27_surj : Function.Surjective (katoTameActual27 p) := by
  intro u
  have hirr := Polynomial.cyclotomic.irreducible_rat (Fact.out : p.Prime).pos
  have hu := (katoTameRoot27_spec p).pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have hc : IsConjRoot ℚ (katoTameRoot27 p ^ (u : ZMod p).val) (katoTameRoot27 p) :=
    (hu.minpoly_eq_cyclotomic_of_irreducible hirr).symm.trans
      ((katoTameRoot27_spec p).minpoly_eq_cyclotomic_of_irreducible hirr)
  obtain ⟨σ,hσ⟩ := hc.exists_algEquiv
  exact ⟨σ,(katoTameActual27_iff p σ u).mpr hσ⟩

theorem katoTameActual27_order : Fintype.card (ZMod p)ˣ = p - 1 := by
  rw [Fintype.card_units, ZMod.card]

theorem katoTameActual27_continuous [TopologicalSpace (ZMod p)ˣ] :
    Continuous (katoTameActual27 p) := by
  rw [continuous_iff_continuousAt]
  intro σ
  have ho : IsOpen {τ : Γ₀ | (σ⁻¹ * τ) (katoTameRoot27 p) = katoTameRoot27 p} :=
    (stabilizer_isOpen_of_isIntegral (K := ℚ) (katoTameRoot27 p)).preimage
      (continuous_const.mul continuous_id)
  have hs : σ ∈ {τ : Γ₀ | (σ⁻¹ * τ) (katoTameRoot27 p) = katoTameRoot27 p} := by
    simp
  apply (continuousAt_const (y := katoTameActual27 p σ)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hs] with τ hτ
  change (σ⁻¹ * τ) (katoTameRoot27 p) = katoTameRoot27 p at hτ
  have he : τ (katoTameRoot27 p) = σ (katoTameRoot27 p) := by
    change σ.symm (τ (katoTameRoot27 p)) = katoTameRoot27 p at hτ
    exact σ.symm_apply_eq.mp hτ
  exact (katoTameActual27_iff p τ _).mpr
    (he.trans ((katoTameActual27_iff p σ _).mp rfl))

#print axioms katoTameActual27_surj
#print axioms katoTameActual27_order
#print axioms katoTameActual27_continuous
end Q484.Signed
