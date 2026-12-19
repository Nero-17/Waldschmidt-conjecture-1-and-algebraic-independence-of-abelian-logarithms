import Q484.Main.ThreeFourN7Paper

namespace Q484.ChartPhysical
open Q484.Arch Q484.Smooth Q484.Readout Q484.Main Q484.FourierCut
open Q484.PositiveSection Q484.Upper Q484.Division Q484.MovingCompare IsDedekindDomain NumberField
open scoped Classical Fin.CommRing NumberField
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

variable {K F I S : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [Fintype I] {p : ℕ} [Fact p.Prime]
    {n N J L bits cc : ℕ} [NeZero N]
local notation "d" => Fintype.card (Fin 1 × Letter (Fin n))
local notation "Y" => JetIndex d J × FullGrid (Fin n) N

theorem threeFourRate23 (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] {R P T W B budget : ℝ}
    (τ : S → F →+* ℂ) (perm : S → Equiv.Perm (FullGrid (Fin n) N))
    (v : Fin d → Fin d → ℂ)
    (good : I → Matrix Y Y F → Prop)
    (physical : (I → Matrix Y Y F) → Prop)
    (corrected : (I → Matrix Y Y F) → Matrix Y Y F → Prop)
    (boxes : ∀ raw : I → Matrix Y Y F, (∀ w, good w (raw w)) →
      ∀ U : Matrix Y Y F,
      ((1-U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2*(cc:ℝ)) →
      letterRates p place budget (fun i : Option I => Option.elim i 1 raw * U) →
      ∀ σ, OriginalRows L bits cc R P T W B ((2:ℝ)^budget) (τ σ) (perm σ) v raw U)
    (sample : ∃ raw : I → Matrix Y Y F, (∀ w, good w (raw w)) ∧ physical raw ∧
      ∃ U : Matrix Y Y F,
      ((1-U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2*(cc:ℝ)) ∧
      letterRates p place budget (fun i : Option I => Option.elim i 1 raw * U) ∧
      corrected raw U) :
    ∃ raw : I → Matrix Y Y F, (∀ w, good w (raw w)) ∧ physical raw ∧
      ∃ U : Matrix Y Y F,
      ((1-U).rank : ℝ) * R^31 ≤ (Fintype.card Y : ℝ) * (2*(cc:ℝ)) ∧
      letterRates p place budget (fun i : Option I => Option.elim i 1 raw * U) ∧
      corrected raw U ∧
      ∀ σ, OriginalRows L bits cc R P T W B ((2:ℝ)^budget) (τ σ) (perm σ) v raw U := by
  obtain ⟨raw,hg,hp,U,hr,rate,hc⟩ := sample
  exact ⟨raw,hg,hp,U,hr,rate,hc,boxes raw hg U hr rate⟩

#print axioms threeFourRate23
end Q484.ChartPhysical
