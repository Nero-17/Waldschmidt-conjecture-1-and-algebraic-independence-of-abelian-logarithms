import Q484.SignedFull.DirectPsiRawChord
import Q484.HeightFull.ChosenTorusCoordinate
import Q484.SignedFull.DirectPsiRawManyEndpoint
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPowerSeries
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


variable [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)
theorem rawPsiManyCoord_chord (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hu : ∀ i r, y i r = σ (u i r))
    (hs : ∀ i, UnitBound ((p:ℝ)^3) (PowerSeries.map σ (S i)))
    (hg : ∀ i, ‖σ (g₂ (.inl i)) / 2‖ ≤ ((p:ℝ)^3)^3)
    (hr : ∀ j, x (.inr (.inr (j,true))) * x (.inr (.inr (j,false))) = 1)
    (h : ∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let w := chosenPhysicalMoving σ n (g₂ (.inl (row j))) y e (row j)
      let E := MvPolynomial.eval₂Hom (C.comp σ) w
      let q := z (.inl (.inl (col j,0)))
      let r := σ (n:F) * σ (x (.inl ())) * z (.inl (.inr j))
      ∃ X₀ Y₀ b : ℕ → K,
      let l := (Y₀ 0-v)/(2*(X₀ 0-a))
      let X₁ := l^2-X₀ 0-a
      HJet X₀ Y₀ b (σ (g₂ (.inl (row j)))) ∧ y (row j) = ![X₀ 0,Y₀ 0,b 0] ∧
      (∀ m, ‖X₀ m‖ ≤ ((p:ℝ)^3)^(m+1)) ∧ ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2 ∧ ‖b 0‖ ≤ (p:ℝ)^3 ∧
      X₀ 0 ≠ a ∧ Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ (g₂ (.inl (row j)))/2)*X₀ 0 = v^2 - 4*a^3 + 2*(σ (g₂ (.inl (row j)))/2)*a ∧
      ‖q‖ ≤ ((p:ℝ)^6)⁻¹ ∧ ‖r‖ ≤ ((p:ℝ)^2)⁻¹ ∧
      σ (x (.inr (.inr (j,true)))) * NormedSpace.exp r *
        hValue (PowerSeries.map σ (S (row j)) * hExpSeries (hJetKernel X₀ (b 0))) q = σ (ρ j) ∧
      jetShift X₀ q 0 = X₁ ∧ jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) ∧
      jetShiftB b q 0 0 = b 0 - z (.inr (col j)) - l ∧
      (‖constantCoeff (chosenPhysicalCenterLog x σ n z row col e j +
        chosenPhysicalH σ (g₂ (.inl (row j))) z w (col j))‖ ≤ ((p:ℝ)^2)⁻¹ ∧
        ∀ k, Summable (fun m : ℕ => coeff k (C q ^ (m+1) * E (psiHKernel (g₂ (.inl (row j))) m)))))
    (j : Unit × P L) (k : Fin d → ℕ) :
    σ (rawPsiManyCoord x n g₂ c t row col e u (fun j s => if s then ρ j else (ρ j)⁻¹) axis j k) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
        (chosenChartCoordinates axis (chosenManyPhysicalGenerators x σ n g₂ z c row col S y e) j) := by

  refine rawPsiManyCoord_eval x σ n g₂ z c t row col S y e u _ axis hu ?_ ?_ ?_ j k
  · intro j s
    obtain ⟨X,Y,b,jet,h0,hX,_,hb,_,_,hq,hr₀,hval,_⟩ := h j
    have he := chosenTorusCoordinate x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j p jet
      (by rw [h0]; rfl) (by rw [h0]; rfl) (by rw [h0]; rfl) hX hb (hs (row j)) hq hr₀ (hr j) s
    dsimp only at he
    rw [he,hval]
    cases s <;> simp
  · intro j
    obtain ⟨X,Y,b,_,h0,_,_,_,hne,_⟩ := h j
    rw [h0]
    exact hne
  · intro j s i
    obtain ⟨X,Y,b,jet,h0,hX,hy,hb,hne,he,hq,_,_,hx',hy',hb',data⟩ := h j
    exact rawPsiChord x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j p s i _ _ X Y b jet
      (by simpa using hX 0) hy hb (hg (row j)) h0 hne he hq hx' hy' hb' data
#print axioms rawPsiManyCoord_chord
end
end Q484.Signed.Direct

