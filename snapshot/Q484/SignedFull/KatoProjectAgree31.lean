import Q484.SignedFull.KatoActualFixed29
namespace Q484.Signed

theorem katoProjectAgree31 {p : ℕ} [Fact p.Prime] {H V : Type}
    [AddCommGroup H] [AddCommGroup V] [Module ℚ_[p] H] [Module ℚ_[p] V]
    (act : (ZMod p)ˣ →* (V ≃ₗ[ℚ_[p]] V)) (res : H →ₗ[ℚ_[p]] V) (cor : V →ₗ[ℚ_[p]] H)
    (tr : ∀ y, res (cor y) = ∑ x : (ZMod p)ˣ, act x y)
    (e : H ≃ₗ[ℚ_[p]] katoFixed29 act) (he : ∀ y, (e y).val = res y) (v : V) :
    let positive := ((↑(p-1) : ℚ_[p])⁻¹) • cor v
    let projected := ((↑(p-1) : ℚ_[p])⁻¹) • ∑ x : (ZMod p)ˣ, act x v
    ∃ hv : projected ∈ katoFixed29 act, e positive = ⟨projected,hv⟩ ∧
      e.symm ⟨projected,hv⟩ = positive := by
  intro positive projected
  have eq : (e positive).val = projected := by
    rw [he]
    unfold positive projected
    rw [map_smul, tr]
  have hv : projected ∈ katoFixed29 act := eq ▸ (e positive).property
  have hh : e positive = ⟨projected,hv⟩ := Subtype.ext eq
  exact ⟨hv,hh,by rw [← hh, e.symm_apply_apply]⟩
#print axioms katoProjectAgree31
end Q484.Signed
