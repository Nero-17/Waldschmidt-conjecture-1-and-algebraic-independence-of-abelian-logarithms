import Q484.MixedSlots.ThreeGridPlaceErrorN6
import Q484.MixedSlots.ThreeGridBox
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth Q484.Arch Q484.Mixed MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
open Q484.FourierCut
variable {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
theorem threeGridPlaceSourceN6 {F K E V ι : Type} [Field F] [Field K] [Field E] [Algebra F K]
    (J : ℕ) [Algebra F ℂ]
    (values : G → ι → K) (P : (Fin d → ℕ) → MvPolynomial V (MvPolynomial ι F))
    (σ₀ : K →ₐ[F] ℂ) (U : (K ≃ₐ[F] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (c : (Fin d → Fin N) → ι → ℂ)
    (read : ∀ (φ : K →ₐ[F] ℂ) (g : K ≃ₐ[F] K), (∀ z, σ₀ (g z) = φ z) →
      ∀ y i, φ (values y i) = c (residuePoint ((U g).val.mulVec y.toAdd)) i)
    (γ : K ≃ₐ[F] K) (π : Equiv.Perm G)
    (hπ : ∀ y, (π y).toAdd = (U γ).val.mulVec y.toAdd) {L : Type} [NormedField L] (σ : K →+* L)
    (u : F →+* E) (ρ : E →+* L) (Γ : V → E)
    (compat : ∀ a, ρ (u a) = σ (algebraMap F K a))
    (a : G → (Fin d → ℕ) → K) (bad : Finset G) (scale : ℝ)
    (h : ∀ y ∉ bad, ∀ j, (∑ t, j t) ≤ J →
      ‖σ (a y j) - eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (γ (values y i))))
        (fun b => ρ (Γ b)) (P j)‖ ≤ (2:ℝ)^(-40 * scale)) :
    let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)) (P j))
    let sample := ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map
      (eval (fun b => ρ (Γ b)))
    ∃ original : Matrix (JetIndex d J × G) (JetIndex d J × G) L,
      ((productJet J a).map σ - original).rank ≤ Fintype.card (JetIndex d J) * bad.card ∧
      ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale) := by
  have equiv (y : G) (i : ι) : values (π y) i = γ (values y i) := by
    apply σ₀.injective
    have lhs := read σ₀ 1 (fun _ => rfl) (π y) i
    have rhs := read (σ₀.comp γ.toAlgHom) γ (fun _ => rfl) y i
    simp only [map_one,Units.val_one,Matrix.one_mulVec,hπ] at lhs
    exact lhs.trans rhs.symm
  apply threeGridPlaceErrorN6 J values P π σ u ρ Γ compat a bad scale
  intro y hy j hj
  simpa only [equiv] using h y hy j hj
#print axioms threeGridPlaceSourceN6
end Q484.ChartPhysical
