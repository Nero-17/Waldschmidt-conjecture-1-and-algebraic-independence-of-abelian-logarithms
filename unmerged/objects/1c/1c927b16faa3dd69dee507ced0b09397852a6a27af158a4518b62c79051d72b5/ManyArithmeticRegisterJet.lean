import Q484.SignedFull.DirectFinalJetManyAll
import Q484.SignedFull.DirectFinalJetInterpolation
import Q484.SignedFull.SplitLocalModel
import Q484.CompareFull.LocalModelEval
namespace Q484.CrystalFull
open Q484.Crystal Q484.JointCrystal Q484.Signed.Direct Q484.Criterion Q484.Tensor Q484.Readout
open Q484.Mixed Q484.Smooth Q484.Arch Q484.Local Matrix MvPolynomial
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem many_arithmetic_register_jet {ι I J₀ C₀ F G : Type} [Field F] [NumberField F]
    [DecidableEq (Col I J₀)] [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀]
    [Fintype (Col I J₀)] [DecidableEq G] {n L : ℕ}
    (φ : F →+* ℂ) (J : ℕ)
    (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ) (row col : J₀ → I)
    (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀)
    (x : FinalParam I J₀ C₀ → Fin L)
    (c : ι → C₀) (hc : ∀ i, c i = (label i).elim curve (fun _ => u₀))
    (A : C₀ → Polynomial F) (z : G → ι × Fin 3 → F)
    (Q : MvPolynomial (ι × Fin 3) F) :
    let marks := fun i => gridNode ℂ (x (.inl i))
    let U := shiftedFrame (fun j => x (.inr j))
    let T := fun y => jetPointFamily (φ ∘ z y) (fun i => φ ((A (c i)).eval 0)/2)
      (fun i j => U (c i) *ᵥ finalSourceVector n₀ marks (label i) (e j))
    let node := fun i => ((x i).val:F) + (finalJetOffset L i:F)
    ((productJet J (fun y k => finalJetPolynomial curve u₀ n₀ row col χ q₀ label e
      (fun i => (A (c i)).eval 0/2) (z y) Q k)).map (eval node)).map φ =
    productJet J (fun y k => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (aeval (T y) (MvPolynomial.map φ Q))) := by
  intro marks U T node
  have h : φ.comp (eval node) = eval₂Hom φ (manyEntries marks U) := by
    ext i
    · simp
    · cases i <;> simp [node,marks,U,finalJetOffset,gridNode,manyEntries,shiftedFrame,apply_ite φ,map_ofNat]
  have resp := finalJetMany_target φ J curve u₀ n₀ row col χ q₀ label e marks U c hc A z
    (fun y => φ ∘ z y) (fun _ _ => rfl)
    (fun i j => finalSourceVector n₀ marks (label i) (e j)) (fun _ _ => rfl) Q
  dsimp only at resp
  rw [← h] at resp
  exact resp

#print axioms many_arithmetic_register_jet
end Q484.CrystalFull

