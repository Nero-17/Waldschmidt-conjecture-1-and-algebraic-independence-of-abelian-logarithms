import Q484.MixedSlots.ThreeGridPlaceSourceN6
import Q484.Local.ReceivingTail
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth Q484.Arch Q484.Mixed MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
open Q484.FourierCut
variable {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
theorem threeGridPlaceTailN6 {F K E V ι : Type} [Field F] [Field K] [Field E] [Algebra F K]
    (J : ℕ) [Algebra F ℂ]
    (values : G → ι → K) (P : (Fin d → ℕ) → MvPolynomial V (MvPolynomial ι F))
    (σ₀ : K →ₐ[F] ℂ) (U : (K ≃ₐ[F] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (c : (Fin d → Fin N) → ι → ℂ)
    (read : ∀ (φ : K →ₐ[F] ℂ) (g : K ≃ₐ[F] K), (∀ z, σ₀ (g z) = φ z) →
      ∀ y i, φ (values y i) = c (residuePoint ((U g).val.mulVec y.toAdd)) i)
    (γ : K ≃ₐ[F] K) (π : Equiv.Perm G)
    (hπ : ∀ y, (π y).toAdd = (U γ).val.mulVec y.toAdd) {L : Type} [NontriviallyNormedField L] [CompleteSpace L] (σ : K →+* L)
    (u : F →+* E) (ρ : E →+* L) (Γ : V → E)
    (compat : ∀ a, ρ (u a) = σ (algebraMap F K a))
    (a : G → (Fin d → ℕ) → K) (bad : Finset G) (scale : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (t : L) (δ C r : ℝ) (ht : ‖t‖ < δ) (ratio : ‖t‖ / δ ≤ (2 : ℝ)^(-r))
    (hp : 0 ≤ scale) (hr : 0 < r) (budget : 41 ≤ r*C)
    (series : ∀ y ∉ bad, ∀ j, (∑ k, j k) ≤ J → ∃ b : ℕ → L,
      eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (γ (values y i))))
        (fun l => ρ (Γ l)) (P j) = ∑' n : ℕ, b n * t ^ n ∧
      (∀ n, ‖b n‖ * δ ^ n ≤ (2 : ℝ)^scale) ∧
      σ (a y j) = ∑ n ∈ Finset.range (⌈C * scale⌉₊ + 1), b n * t ^ n) :
    let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)) (P j))
    let sample := ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map
      (eval (fun b => ρ (Γ b)))
    ∃ original : Matrix (JetIndex d J × G) (JetIndex d J × G) L,
      ((productJet J a).map σ - original).rank ≤ Fintype.card (JetIndex d J) * bad.card ∧
      ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale) := by
  apply threeGridPlaceSourceN6 J values P σ₀ U c read γ π hπ σ u ρ Γ compat a bad scale
  intro y hy j hj
  obtain ⟨b,hb,hg,ha⟩ := series y hy j hj
  rw [ha,norm_sub_rev]
  exact receivingSeriesTail ultra b t _ ht hb hg le_rfl ratio hp hr budget
#print axioms threeGridPlaceTailN6
end Q484.ChartPhysical
