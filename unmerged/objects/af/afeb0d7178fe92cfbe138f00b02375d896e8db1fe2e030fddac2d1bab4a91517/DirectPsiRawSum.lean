import Q484.SignedFull.DirectPsiRawActualSum
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (c t : I → F)
    (row col : J → I) (S : PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option maxHeartbeats 1800000

open Q484.Readout Q484.Height.MarkedProjection
variable [CompleteSpace K] [IsUltrametricDist K]
    (u : I → Fin 3 → F) (ρ : J → F)


variable [Nonempty (MarkParam I J)] [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
theorem directPsiRawSum (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (B : ℕ)
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (hkernel : ∀ i m, ‖σ ((psiHKernel g₂ i).coeff m)‖ ≤ ((p:ℝ)^(B+1))^(i+1))
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(B+15))⁻¹)
    (hscalar : ‖σ (x (.inl ()))‖ ≤ 1)
    (ht : ∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹)
    (X₀ Y₀ b : I → ℕ → K) (jet : ∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ g₂))
    (hx : ∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^3) (hy : ∀ i, ‖Y₀ i 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^3) (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    (hend : ∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0])
    (hu : ∀ i r, y i r = σ (u i r))
    (hs : UnitBound ((p:ℝ)^3) (PowerSeries.map σ S))
    (hr : ∀ j, x (.inr (.inr (j,true))) * x (.inr (.inr (j,false))) = 1)
    (h : ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let r := σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))
      ∃ X₀ Y₀ b : ℕ → K,
      let l := (Y₀ 0-v)/(2*(X₀ 0-a))
      let X₁ := l^2-X₀ 0-a
      HJet X₀ Y₀ b (σ g₂) ∧ y (row j) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ g₂/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ g₂/2)*a ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ S * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (col j)) - l) :
    ∀ (p : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
      let T := psiChartSeries g₂ n row col S axis p
      HasSum (fun h => eval₂Hom σ z ((chosenPsiSeries e row col (chosenGeneratorField (n:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (σ (Q484.Local.letterCoeff p (rawPsiCoord x n g₂ c t row col e u (fun j s => if s then ρ j else (ρ j)⁻¹) axis) k)) := by
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hbound := hs.mono (one_le_pow₀ hp1) (pow_le_pow_right₀ hp1 (show 3 ≤ 5 by decide))
  have h0 : PowerSeries.constantCoeff S ≠ 0 := by
    intro h
    have hu := hs.1
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff,h,map_zero] at hu
    exact zero_ne_one hu
  have hS (s : Bool) : UnitBound ((p:ℝ)^5) (PowerSeries.map σ (if s then S else S⁻¹)) := by
    cases s
    · apply hbound.of_mul_eq_one (one_le_pow₀ hp1)
      change PowerSeries.map σ S * PowerSeries.map σ S⁻¹ = 1
      rw [← map_mul,PowerSeries.mul_inv_cancel _ h0,map_one]
    · exact hbound
  exact directPsiRawActualSum x σ n g₂ z c t row col S y e u ρ axis p B hc hkernel hq hscalar
    ht hS X₀ Y₀ b jet hx hy hb hg hz hstart hend hu hs hr h
#print axioms directPsiRawSum
end
end Q484.Signed.Direct
