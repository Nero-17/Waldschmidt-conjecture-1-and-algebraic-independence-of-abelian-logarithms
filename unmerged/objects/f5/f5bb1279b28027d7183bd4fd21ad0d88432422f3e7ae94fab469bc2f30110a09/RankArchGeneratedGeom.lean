import Q484.HeightFull.RankStopTowerProj
import Q484.HeightFull.RankArchGeneratedSample
import Q484.HeightFull.ChosenTowerLocalInvariant
import Q484.HeightFull.ChosenTowerLocalAssemble
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
def rankArchGeneratedGeom {I F B K : Type} [LinearOrder I] [Fintype I] [Field F] [CharZero F]
    [AddCommGroup B] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    {d N : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coordinates : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ))
    (σ : F →+* K) (n : ℕ) (z : MarkParam I (PairIndex I) → K)
    (g : F) (series : PowerSeries F) (c t : I → F)
    (ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (D : PowerSeries K) (H : AddSubgroup B)
    (proj : I → (Fin d → ZMod N) → B ⧸ H)
    (actual : PairIndex I → (Fin d → ZMod N) → K) : Prop :=
    let β := fun _ : PsiAxis I => lab
    let root := fun a => ((roots a).val.toMul : F)
    (∀ shift : Equiv.Perm (Multiplicative (Fin d → ZMod N)),
    (∀ y₀, (columnSplit I N ((shift y₀).toAdd ∘ e.symm)).1.1 =
      (columnSplit I N (y₀.toAdd ∘ e.symm)).1.1) →
    (∀ y₀ i, proj i y₀.toAdd =
      QuotientAddGroup.mk' H (chosenManyGeneratorBase β ((shift y₀).toAdd ∘ e.symm) (.inl i))) →
    (∀ (y₀ : Multiplicative (Fin d → ZMod N)), ok y₀.toAdd →
    let w := shift y₀
    let u := values y₀.toAdd
    let V := fun j => actual j y₀.toAdd
    let x := chosenManyGeneratorPoint e β (fun _ => coordinates) root w
    let P := fun i : I => chosenManyGeneratorBase β (w.toAdd ∘ e.symm) (.inl i)
    let X := fun i => initialX (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let Y := fun i => initialY (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let b := fun i => initialB (σ (coordinates (P i) 1)) (σ (coordinates (P i) 2)) (σ (coordinates (P i) 0)) (σ g)
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let y := fun i r => σ (u i r)
    (∀ i r, let s := chosenShiftBase x σ n z i
      ![jetShift (X i) (s 0) 0,jetShift (Y i) (s 0) 0,jetShiftB (b i) (s 0) (s 1) 0] r = y i r) ∧
    (∀ i, ‖y i 0‖ ≤ (p:ℝ)^3 ∧ ‖y i 1‖ ≤ ((p:ℝ)^3)^2 ∧ ‖y i 2‖ ≤ (p:ℝ)^3) ∧
    (∀ j, V j = hValue (initialH D (y (row j) 0) (y (row j) 1) (y (row j) 2) (σ g))
      (z (.inl (.inl (col j,0))))) ∧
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
      jetShiftB (initialB X Y B (σ g)) q 0 0 = B - z (.inr (col j)) - (Y-v)/(2*(X-a))))) 
end Q484.Signed.Direct
