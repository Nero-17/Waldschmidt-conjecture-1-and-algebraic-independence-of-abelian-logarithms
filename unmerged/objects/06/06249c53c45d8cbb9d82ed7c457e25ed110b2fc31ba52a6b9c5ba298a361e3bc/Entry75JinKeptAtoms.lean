import Q484.JointCrystal.Entry75JinBoxAtoms
import Q484.HeightFull.RankArchShift
import Q484.JointCrystal.Entry75JinPureShort
import Q484.JointCrystal.CurveBoxChartPoints
namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Tensor Q484.HeightDisk MvPolynomial Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 2400000
variable {F K V I : Type} [Field F] [CharZero F] [DecidableEq F] [NontriviallyNormedField K]
    [DecidableEq K] [CharZero K] [IsUltrametricDist K] [LinearOrder I]
    {N : ℕ} [NeZero N]
theorem entry75JinKeptAtoms
    (D : Bool → WeierstrassCurve.Affine F) (M : Bool → WeierstrassCurve F)
    [∀ b, (M b).IsElliptic] [∀ b, (D b).IsElliptic]
    (a1 : ∀ b, (D b).a₁ = 0) (a2 : ∀ b, (D b).a₂ = 0) (a3 : ∀ b, (D b).a₃ = 0)
    (a4 : ∀ b, (D b).a₄ = -(M b).c₄/48) (a6 : ∀ b, (D b).a₆ = -(M b).c₆/864)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K] (σ : F →+* K)
    (h : ∀ b, ‖σ (M b).a₁‖ ≤ 1 ∧ ‖σ (M b).a₂‖ ≤ 1 ∧ ‖σ (M b).a₃‖ ≤ 1 ∧
      ‖σ (M b).a₄‖ ≤ 1 ∧ ‖σ (M b).a₆‖ ≤ 1) (cop : ¬ p ∣ N)
    (A : Bool → Type) [∀ b, AddCommGroup (A b)]
    (β : ∀ b, killedBy N (A b) ≃+ ZMod N × ZMod N) (f : ∀ b, A b →+ (D b).Point)
    [Fintype I] {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I))
    (r : I → ZMod N × ZMod N) (c : PairIndex I → ZMod N)
    (b : (I → ZMod N × ZMod N) → PairIndex I → ZMod N)
    (Q P : I → A true) (x : V → K) {δ : ℝ} (hd : 0 ≤ δ)
    (poly : (Fin d → ZMod N) → I → MvPolynomial V F)
    (y : Multiplicative (Fin d → ZMod N)) :
    let w := rankArchShift idx r c (fun _ a _ => b a) y
    let Y := fun i => curveBoxMarkedPoint (β true) Q i (y.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) y.toAdd)
    let Z := fun i => curveBoxMarkedPoint (β true) 0 i (y.toAdd (idx.symm .scalar))
      (curveBoxPair idx (.inl i) w.toAdd)
    let marked := fun i => (p:F)^3 * markedX (f true (Y i))
    let a := fun u b j => (p:F)^3 * markedX (f b (orbitPurePoint (β b) u b j))
    let atom : CurveBoxBlock I → F :=
      Sum.elim marked (Sum.elim (a (y.toAdd ∘ idx.symm) true) (a (y.toAdd ∘ idx.symm) false))
    let approx : CurveBoxBlock I → MvPolynomial V F := Sum.elim (poly w.toAdd)
      (Sum.elim (C ∘ a (w.toAdd ∘ idx.symm) true) (C ∘ a (w.toAdd ∘ idx.symm) false))
    curveBoxPointKeep idx (β false) (β true) Q P y.toAdd →
    curveBoxPointKeep idx (β false) (β true) 0 0 w.toAdd →
    (∀ i, Y i ≠ 0 → Z i ≠ 0 →
      localPair 1 δ (σ (marked i)) (eval x (MvPolynomial.map σ (poly w.toAdd i)))) →
    ∀ j, localPair 1 δ (σ (atom j)) (eval x (MvPolynomial.map σ (approx j))) := by
  intro w Y Z marked a atom approx hy hw hm
  have hpure : (columnSplit I N (w.toAdd ∘ idx.symm)).2 =
      (columnSplit I N (y.toAdd ∘ idx.symm)).2 := by
    unfold w
    rw [rankArchShift_split]
  refine entry75JinBoxAtoms D M a1 a2 a3 a4 a6 p σ h cop A β f _ _ hpure x hd marked (poly w.toAdd) ?_
  intro i
  apply hm
  · intro e
    exact hy.1 i (Finset.mem_insert.mpr (Or.inl e))
  · intro e
    apply hw.1 i
    apply Finset.mem_insert.mpr
    left
    simpa only [Z,curveBoxMarkedPoint,Pi.zero_apply,smul_zero,zero_add] using e
#print axioms entry75JinKeptAtoms
end Q484.HeightGrid
