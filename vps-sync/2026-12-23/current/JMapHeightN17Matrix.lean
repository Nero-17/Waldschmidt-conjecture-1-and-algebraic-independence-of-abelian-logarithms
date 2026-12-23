import JActualSixth17
namespace Q484.Native1421

theorem n17_matrix {ι Node F L : Type} [Field F] [Field L] [Algebra F L]
    [Fintype ι] [DecidableEq ι]
    (τ : ℂ) (hτ : τ ≠ 0)
    (Ω : (F →+* ℂ) → Matrix ι ι ℂ) (K : Node → Matrix ι ι ℂ)
    (hK : ∀ a, IsUnit (K a).det) (hΩ : ∀ b, IsUnit (Ω b).det)
    (Γp : Node) :
    let res := fun ρ : L →+* ℂ => ρ.comp (algebraMap F L)
    let M := fun a (ρ : L →+* ℂ) => (K a)⁻¹ * Ω (res ρ)
    let D := fun b => τ • (Ω b)⁻¹
    (∀ a ρ, τ • (M a ρ)⁻¹ = D (res ρ) * K a) ∧
    (∀ ρ ξ, (τ • (M Γp ρ)⁻¹).mulVec ξ =
      (D (res ρ)).mulVec ((K Γp).mulVec ξ)) := by
  intro res M D
  have hi : ∀ a ρ, τ • (M a ρ)⁻¹ = D (res ρ) * K a := by
    intro a ρ
    have h := sixth17PeriodCoordinates τ res M D Ω K (isUnit_iff_ne_zero.mpr hτ)
      hK hΩ (fun _ _ => rfl) (fun _ => rfl) (RingHom.id ℂ) a ρ
    have hid (B : Matrix ι ι ℂ) : B.map (RingHom.id ℂ) = B := by ext; rfl
    simpa only [hid,RingHom.id_apply] using h
  refine ⟨hi,?_⟩
  intro ρ ξ
  rw [hi,Matrix.mulVec_mulVec]
end Q484.Native1421
