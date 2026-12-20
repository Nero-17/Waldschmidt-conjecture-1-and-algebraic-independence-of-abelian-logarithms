import Q484.HeightFull.MarkedDeletion
import Q484.HeightFull.MarkedOrbitAxisFull
import Q484.HeightFull.ChosenGraphSample

namespace Q484.Height.ComplexFactor
open Q484.Crystal Q484.Smooth MarkedProjection Filter
open Q484.Main Q484.Stopping Q484.General Q484.OneEquation Q484.MovingCompare Q484.QuantTheta
open Q484.Readout Q484.FourierCut Q484.Compression Q484.Corners
open scoped Classical Matrix
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency true
private theorem sample_matrix_aux {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {F : Set (κ → ℤ)} {P : Finset ℕ}
    [∀ l : ↥P, Fact l.val.Prime] {p k n q m d : ℕ} [NeZero (m^k)]
    (sel : m = sampledIndex F P q ∧ ConditionedAt e h F P p k n q)
    (hq : q ∣ m^k) (hd : ∀ l : ↥P, l.val ∣ m^k)
    (B : ∀ l : ↥P, Submodule (ZMod l.val) (κ → ZMod l.val))
    (compl : ∀ l, IsCompl (reducedEquationLattice l.val F) (B l))
    (ix : (Fin k → Fin d) ≃ κ) (v : (Fin k → Fin d) → ℂ) (hv : v = h ∘ ix) :
    let S := samplingSubgroup e P hq hd B
    let S' := S.map (permute ix (m^k)).toAddMonoidHom
    S'.index = m ∧ ∀ [Fintype S'], sampledBounds v m k (m^k) S' := by
  subst v
  obtain ⟨rfl,cond⟩ := sel
  obtain ⟨_,_,_,_,_,_,_,_,hc⟩ := cond
  obtain ⟨hi,_,hs⟩ := hc B compl
  intro S S'
  refine ⟨(S.index_map_equiv (permute ix _)).trans hi,?_⟩
  intro ft
  exact permuteSample ix (S:=S) hs

theorem rankStopSampleMatrix {d k : ℕ} {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ) (u : ℂ)
    (χ q : ∀ i, Q484.Height.MarkedProjection.Labels (upperMarks (I:=I)) i → ℂ)
    (w : Col I (PairIndex I) → ℂ) (hw : ∀ j, stopped idx.symm Ω b γ u j = w (idx j)) :
    let M := jetSymbol (algebraicMatrix ((modeColumns I).trans idx.symm) χ q
      (fullPeriods idx.symm Ω b γ) (columnFlip ∘ idx))
    ∃ V : Matrix (Fin d) (Fin d) ℂ, V * M = 1 ∧
      ∀ᶠ m : ℕ in atTop, 1 ≤ (m:ℝ) ∧
      (∀ i j, ‖M i j‖ ≤ (m:ℝ)) ∧ (∀ i j, ‖V i j‖ ≤ (m:ℝ)) ∧
      ∀ [NeZero (m^k)] {F : Set ((Fin k → Col I (PairIndex I)) → ℤ)} {P : Finset ℕ}
        [∀ l : ↥P, Fact l.val.Prime] {p n q₀ : ℕ}
        (sel : m = sampledIndex F P q₀ ∧ ConditionedAt (fun _ : Fin k => Col.scalar)
          (fun x => ∏ t, w (x t)) F P p k n q₀)
        (hq : q₀ ∣ m^k) (hd : ∀ l : ↥P, l.val ∣ m^k)
        (B : ∀ l : ↥P, Submodule (ZMod l.val) ((Fin k → Col I (PairIndex I)) → ZMod l.val))
        (compl : ∀ l, IsCompl (reducedEquationLattice l.val F) (B l))
        (E : Type) [Field E] (σ : E →+* ℂ),
        let ix := Equiv.arrowCongr (Equiv.refl (Fin k)) idx
        let S := samplingSubgroup (fun _ : Fin k => Col.scalar) P hq hd B
        let S' := S.map (permute ix (m^k)).toAddMonoidHom
        S'.index = m ∧ ∀ [Fintype S'], sampledBounds
          (globalFullTransform (fun _ : Fin k => M) (fun x => σ (orbitAxis idx E k x))) m k (m^k) S' := by
  intro M
  obtain ⟨V,hV,ht⟩ := orbitAxis_full idx k Ω hΩ b γ u χ q
  refine ⟨V,hV,?_⟩
  filter_upwards [orbitAxis_bound M V] with m hm
  refine ⟨hm.1,hm.2.1,hm.2.2,?_⟩
  intro nz F P fact p n q₀ sel hq hd B compl E _ σ ix S S'
  refine sample_matrix_aux sel hq hd B compl ix _ ?_
  exact (ht E σ).trans (by funext x; simp only [hw]; rfl)

#print axioms rankStopSampleMatrix
end Q484.Height.ComplexFactor
