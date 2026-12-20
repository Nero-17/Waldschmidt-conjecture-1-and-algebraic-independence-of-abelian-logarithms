import Q484.Katz.Entry77GridShortCoeffs
import Q484.Katz.Entry77JetPoint
namespace Q484.Katz
open Q484.CrystalFull
variable {L F K : Type} [Field L] [CharZero L] [Field F] [Field K] [CharZero K] [Algebra L F]

noncomputable def entry77GridG₂ (fixed : Fin 2 → L) (E : WeierstrassCurve L)
    (j : Entry77Axes) : L := j.1.elim (fixed j.2) (fun _ => E.c₄/12)

theorem entry77GridEndpointCoeffs (σ : F →+* K) (φ : L →+* K)
    (compat : σ.comp (algebraMap L F) = φ) (E₀ E₁ : WeierstrassCurve L)
    (u : L) (hu : u ≠ 0) (fixed : Fin 2 → L) :
    let W₀ := jetModelFive (jetModelCoeffs E₀) (jetModelSlope E₀ E₁ u)
    let A := fun _ : Unit => W₀.c₄ * Polynomial.C (12:L)⁻¹
    let U := W₀.map ((Polynomial.evalRingHom 0).comp (Polynomial.mapRingHom φ))
    let V := W₀.map ((Polynomial.evalRingHom (φ u)).comp (Polynomial.mapRingHom φ))
    let g₂ := entry77GridG₂ fixed E₁
    let g₂' := entry77GridG₂ fixed E₀
    let g₀ := φ ((A ()).eval 0)
    let g₁ := φ ((A ()).eval u)
    Entry77GridShortCoeffs E₀ σ U ∧ Entry77GridShortCoeffs E₁ σ V ∧
    (∀ i, g₂ (none,i) = g₂' (none,i)) ∧
    (∀ i, φ (g₂' (some (),i)) = g₀) ∧
    (∀ i, φ (g₂ (some (),i)) = g₁) ∧
    g₀ = U.c₄/12 ∧ g₁ = V.c₄/12 := by
  intro W₀ A U V g₂ g₂' g₀ g₁
  obtain ⟨hU,hV,h₀,h₁⟩ := entry77FullSectionsEnds φ E₀ E₁ u hu
  change U = E₀.map φ at hU
  change V = E₁.map φ at hV
  have e₀ : g₀ = U.c₄/12 := by
    change g₀/2 = U.c₄/24 at h₀
    linear_combination 2*h₀
  have e₁ : g₁ = V.c₄/12 := by
    change g₁/2 = V.c₄/24 at h₁
    linear_combination 2*h₁
  refine ⟨entry77GridShortCoeffs E₀ σ φ compat U hU,
    entry77GridShortCoeffs E₁ σ φ compat V hV,fun _ => rfl,?_,?_,e₀,e₁⟩
  · intro i
    change φ (E₀.c₄/12) = g₀
    rw [e₀,hU,WeierstrassCurve.map_c₄,map_div₀,map_ofNat]
  · intro i
    change φ (E₁.c₄/12) = g₁
    rw [e₁,hV,WeierstrassCurve.map_c₄,map_div₀,map_ofNat]
#print axioms entry77GridEndpointCoeffs
end Q484.Katz
