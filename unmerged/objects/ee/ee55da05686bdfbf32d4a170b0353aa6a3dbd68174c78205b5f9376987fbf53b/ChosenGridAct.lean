import Q484.HeightFull.OrbitBaseJetGrid
import Q484.HeightComplex.BadOpen
import Q484.HeightFull.ChosenTransportArguments
namespace Q484.Height
open Q484.Upper Q484.Crystal Q484.Mixed Q484.FourierCut Q484.HeightGrid
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ κ) (B A : CoordinateAut κ N)
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem chosenGridColumns (x : G) :
    (orbitGridPerm e B x).toAdd ∘ e.symm = B (x.toAdd ∘ e.symm) := by
  change (B (x.toAdd ∘ e.symm) ∘ e) ∘ e.symm = _
  rw [Function.comp_assoc, e.self_comp_symm, Function.comp_id]

theorem chosenGridAct (x : G) :
    orbitGridPerm e A (orbitGridPerm e B x) = orbitGridPerm e (B.trans A) x := by
  change Multiplicative.ofAdd (A ((orbitGridPerm e B x).toAdd ∘ e.symm) ∘ e) = _
  rw [chosenGridColumns]
  rfl

theorem chosenGridCenter (x : G) :
    let v := (B.trans A) (x.toAdd ∘ e.symm)
    hpComplexCenter (orbitGridPerm e A (orbitGridPerm e B x)) =
      fun j => (gridPoint (residuePoint (v ∘ e)) j : ℂ) := by
  rw [chosenGridAct]
  rfl

theorem chosenGridLift (x : G) :
    hpComplexCenter (orbitGridPerm e B x) ∘ e.symm =
      fun i => ((B (x.toAdd ∘ e.symm) i).val : ℂ) / (N:ℂ) := by
  funext i
  change Complex.ofReal (((((orbitGridPerm e B x).toAdd ∘ e.symm) i).val : ℝ) / (N:ℝ) : ℝ) = _
  rw [chosenGridColumns]
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]

theorem chosenPeriodLift {I J : Type} [Fintype (Col I J)] [DecidableEq (Col I J)]
    (idx : Fin d ≃ Col I J) (D : CoordinateAut (Col I J) N) (x : G) (n : ℂ) (hn : n ≠ 0) :
    let w := fun i => ((D (x.toAdd ∘ idx.symm) i).val : ℂ) / (N:ℂ)
    (normalizedEquiv n hn).symm (hpComplexCenter (orbitGridPerm idx D x) ∘ idx.symm) =
      (w .scalar, fun i => (-n * w (.log i 0), -n * w (.log i 1)),
       fun j => -n * w (.center j), Sum.elim
         (fun j => (w (.moving 0 j), w (.moving 1 j)))
         (fun j => (w (.fixed 0 j), w (.fixed 1 j)))) := by
  intro w
  rw [chosenGridLift]
  rfl

theorem chosenGridOrbit {I E Y Γ : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup Y]
    [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ Y]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I)) (P Q : E) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
    (basis : killedBy N E ≃+ TorsionCoords I N) (β : killedBy N Y ≃+ ZMod N × ZMod N)
    (D : CoordinateAut (Col I (PairIndex I)) N) (g : Γ) (x : G) :
    let π := orbitGridPerm idx D
    let act := D.trans (columnProduct (columnLinear N P Q hQ fixed basis) (pureRepresentation N β) g)
    let v := act (x.toAdd ∘ idx.symm)
    g • orbitMarkedPoint Q basis ((π x).toAdd ∘ idx.symm) = orbitMarkedPoint Q basis v ∧
    (∀ side j, g • orbitPurePoint β ((π x).toAdd ∘ idx.symm) side j = orbitPurePoint β v side j) ∧
    hpComplexCenter (orbitGridPerm idx act x) = fun j => (gridPoint (residuePoint (v ∘ idx)) j : ℂ) := by
  intro π act v
  unfold π
  rw [chosenGridColumns]
  exact ⟨orbitMarkedPoint_eq P Q hQ fixed basis β g _,orbitPurePoint_eq P Q hQ fixed basis β g _,rfl⟩

#print axioms chosenPeriodLift
#print axioms chosenGridOrbit
#print axioms chosenGridAct
#print axioms chosenGridCenter
#print axioms chosenGridLift
end
end Q484.Height


