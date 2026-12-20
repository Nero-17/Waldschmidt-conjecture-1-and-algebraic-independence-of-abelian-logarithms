import Q484.HeightFull.ChosenTowerLocalJet
import Q484.HeightFull.ChosenTowerLocalBase
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem chosenTowerLocalRow {I F B K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F) (c t : I → F)
    (w : Multiplicative (Fin d → ZMod N)) (u : I → Fin 3 → F) (V : PairIndex I → K)
    (D : PowerSeries K) (hs : PowerSeries.map σ series = scalarSeries D)
    (hN : ¬ p ∣ N) (hz : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^39)⁻¹) :
    let root := fun a => ((roots a).val.toMul : F)
    let β := fun _ : PsiAxis I => lab
    let x := chosenManyGeneratorPoint e β (fun _ => coordinates) root w
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ e.symm) (.inl i)
    let X := fun i => initialX (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let Y := fun i => initialY (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let b := fun i => initialB (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let y := fun i r => σ (u i r)
    (∀ i r, let s := chosenShiftBase x σ n z i
      ![jetShift (X i) (s 0) 0,jetShift (Y i) (s 0) 0,jetShiftB (b i) (s 0) (s 1) 0] r = y i r) →
    (∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3) →
    (∀ j, V j = hValue (initialH D (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ g))
      (z (.inl (.inl (col j,0))))) →
    (∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X := y (row j) 0
      let Y := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X Y B (σ g)) q 0
      let W := jetShift (initialY X Y B (σ g)) q 0
      Y^2 - 4*X^3 + 2*(σ g/2)*X = v^2 - 4*a^3 + 2*(σ g/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ g)) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a)))) →
    ∃ (y : I → Fin 3 → K) (X₀ Y₀ b : I → ℕ → K) (Ds : I → PowerSeries K),
    (∀ i, HJet (X₀ i) (Y₀ i) (b i) (σ g))
    ∧ (∀ i a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    ∧ (∀ i r, σ (x (directPsiAxis i r)) = ![b i 0,X₀ i 0,Y₀ i 0] r)
    ∧ (∀ i, y i = let t := chosenShiftBase x σ n z i
      ![jetShift (X₀ i) (t 0) 0,jetShift (Y₀ i) (t 0) 0,jetShiftB (b i) (t 0) (t 1) 0])
    ∧ (∀ i r, y i r = σ (u i r))
    ∧ (∀ i, PowerSeries.map σ series = scalarSeries (Ds i))

    ∧ (∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3)

    ∧ (∀ j, V j = hValue (initialH (Ds (row j)) (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ g))
      (z (.inl (.inl (col j,0)))))
    ∧ (∀ j,
      let a := (σ (c (col j)))⁻¹
      let v := σ (t (col j))
      let q := z (.inl (.inl (col j,0)))
      let X := y (row j) 0
      let Y := y (row j) 1
      let B := y (row j) 2
      let U := jetShift (initialX X Y B (σ g)) q 0
      let W := jetShift (initialY X Y B (σ g)) q 0
      Y^2 - 4*X^3 + 2*(σ g/2)*X = v^2 - 4*a^3 + 2*(σ g/2)*a ∧
      X ≠ a ∧ (X-a)^2*(U+X+a)=(Y-v)^2/4 ∧ (X-a)*(W+Y)=(Y-v)*(X-U) ∧
      jetShiftB (initialB X Y B (σ g)) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a)))) := by
  intro root β x P X Y b row col y moved bounds hv chord
  have jet := chosenTowerLocalJet e lab coordinates root σ g w
  have small := chosenTowerLocalBase p hN e lab coordinates root σ n z hz w
  refine ⟨y,X,Y,b,fun _ => D,jet.2.1,small.1,jet.2.2,?_,fun _ _ => rfl,fun _ => hs,bounds,hv,chord⟩
  intro i
  exact funext fun r => (moved i r).symm
#print axioms chosenTowerLocalRow
end Q484.Signed.Direct
