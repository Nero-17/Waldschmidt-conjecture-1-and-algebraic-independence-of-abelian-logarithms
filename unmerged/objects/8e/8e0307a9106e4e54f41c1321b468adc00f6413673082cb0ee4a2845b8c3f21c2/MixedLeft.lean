import Q484.QuantFull.MixedLeftIdeal
namespace Q484.QuantTheta
open Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut
open Q484.ChartPhysical
open scoped Classical Fin.CommRing Matrix
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [Fintype A] [DecidableEq A]
  {d N J k m : ℕ} [NeZero N] {β F : Type} [Field F]
local notation "G" => Multiplicative (Fin d → ZMod N)
local notation "Y" => JetIndex d J × FullGrid A N
local notation "X" => JetIndex d J × G

theorem mixedLeft (e : Fin d ≃ Letter A) (M : Matrix (Fin d) (Fin d) ℂ)
    (τ : F →+* ℂ) (ζ : F) (hζ : τ ζ = ZMod.stdAddChar (1 : ZMod N))
    (raw : BoundedFrequency d m → Matrix Y Y F)
    {bad : ℕ} {ε : ℝ}
    (hphys : ∀ w, ∃ D B : Matrix Y Y ℂ, (raw w).map τ =
        productJet J (mixedMode (N:=N) e M w) + D + B ∧
      D.rank ≤ bad ∧ ∀ i j, ‖B i j‖ ≤ ε) :
    let ix := Equiv.prodCongr (Equiv.refl (JetIndex d J)) (mixedOrder e N)
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
    ∀ (r : Fin k × β) (w : BoundedFrequency d m),
    ∃ D B : Matrix X X ℂ, ((raw w).submatrix ix ix).map τ =
      frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
        (fun _ => M) J r w + D + B ∧
      D.rank ≤ bad ∧ ∀ i j, ‖B i j‖ ≤ ε := by
  intro ix χ hχ r w
  obtain ⟨D,B,h,hD,hB⟩ := hphys w
  refine ⟨D.submatrix ix ix,B.submatrix ix ix,?_,by rw [Matrix.rank_submatrix]; exact hD,
    fun i j => hB (ix i) (ix j)⟩
  have hh := mixedLeftIdeal e M τ ζ hζ χ hχ r w J
  dsimp only at hh
  rw [← hh]
  exact congrArg (fun A : Matrix Y Y ℂ => A.submatrix ix ix) h

#print axioms mixedLeft
end
end Q484.QuantTheta
