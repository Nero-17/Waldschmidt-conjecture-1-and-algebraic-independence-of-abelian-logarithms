import Q484.SignedFull.DirectPsiRawManyActual
import Q484.SignedFull.DirectPsiRawManyMatch
import Q484.SignedFull.DirectPsiManyHData
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : PsiAxis I → F)
    (z : MarkParam I J → K) (c t : I → F)
    (row col : J → I) (S : I → PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option maxHeartbeats 1800000

open Q484.Readout Q484.Height.MarkedProjection
variable [CompleteSpace K] [IsUltrametricDist K]
    (u : I → Fin 3 → F) (ρ : J → F)


variable [Nonempty (MarkParam I J)] [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
theorem directPsiManyRawActualSum (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K] (B : ℕ)
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (hkernel : ∀ a : I, ∀ i m, ‖σ ((psiHKernel (g₂ (.inl a)) i).coeff m)‖ ≤ ((p:ℝ)^(B+1))^(i+1))
    (hq : ∀ i, ‖z (.inl (.inl (i,0)))‖ ≤ ((p:ℝ)^(B+15))⁻¹)
    (hscalar : ‖σ (x (.inl ()))‖ ≤ 1)
    (ht : ∀ j, ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹)
    (hS : ∀ i : I, ∀ sign : Bool, UnitBound ((p:ℝ)^5) (PowerSeries.map σ (if sign then S i else (S i)⁻¹)))
    (X₀ Y₀ b : I → ℕ → K) (jet : ∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ (g₂ (.inl i))))
    (hx : ∀ i, ‖X₀ i 0‖ ≤ (p:ℝ)^3) (hy : ∀ i, ‖Y₀ i 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ∀ i, ‖b i 0‖ ≤ (p:ℝ)^3) (hg : ∀ i : I, ‖σ (g₂ (.inl i)) / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    (hend : ∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0])
    (hu : ∀ i r, y i r = σ (u i r))
    (hs : ∀ i : I, UnitBound ((p:ℝ)^3) (PowerSeries.map σ (S i)))
    (hr : ∀ j, x (.inr (.inr (j,true))) * x (.inr (.inr (j,false))) = 1)
    (h : ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let r := σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))
      ∃ X₀ Y₀ b : ℕ → K,
      let l := (Y₀ 0-v)/(2*(X₀ 0-a))
      let X₁ := l^2-X₀ 0-a
      HJet X₀ Y₀ b (σ (g₂ (.inl (row j)))) ∧ y (row j) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ (g₂ (.inl (row j)))/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (row j)))/2)*a ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ (S (row j)) * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (col j)) - l) :
    ∀ (p : MvPolynomial (Unit × P L) F) (k : Fin d → ℕ),
      let T := psiManyChartSeries (fun i => g₂ (.inl i)) n row col S axis p
      HasSum (fun h => eval₂Hom σ z ((chosenPsiSeries e row col (chosenManyGeneratorField (n:F) g₂)
        x (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex k).layer c h))
        (σ (Q484.Local.letterCoeff p (rawPsiManyCoord x n g₂ c t row col e u (fun j s => if s then ρ j else (ρ j)⁻¹) axis) k)) := by
  apply directPsiRawManyChartSum x σ n g₂ z c row col S y e axis p B hc hkernel hq hscalar
    ht hS X₀ Y₀ b jet hx hy hb hg hz hstart hend
  apply rawPsiManyCoord_chord x σ n g₂ z c t row col S y e u ρ axis p hu hs hg hr
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  intro j
  obtain ⟨X,Y,b',hj,h0,hX,hY,hB,hn,he,hv,hx',hy',hb'⟩ := h j
  refine ⟨X,Y,b',hj,h0,hX,hY,hB,hn,he,?_,?_,hv,hx',hy',hb',?_⟩
  · exact (hq _).trans (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (show (1:ℝ) ≤ p by exact_mod_cast hp.out.one_le) (by omega)))
  · rw [map_natCast,mul_comm (n:K),mul_assoc,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hscalar).trans ((ht j).trans
      (inv_anti₀ (by positivity) (pow_le_pow_right₀
        (show (1:ℝ) ≤ p by exact_mod_cast hp.out.one_le) (by decide))))
  · exact chosenManyPhysicalHData x σ n g₂ z row col y e j p B hkernel hq hscalar ht
      X₀ Y₀ b jet hx hy hb hg hz hstart hend
#print axioms directPsiManyRawActualSum
end
end Q484.Signed.Direct

