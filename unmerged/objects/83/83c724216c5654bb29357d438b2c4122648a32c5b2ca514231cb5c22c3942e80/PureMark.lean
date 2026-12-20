import Q484.QuantFull.PureReceive
import Q484.ChartPhysical.MixedGridCenter
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]

open Q484.FourierCut Q484.ChartPhysical Q484.General
local notation "ω" => (2*Real.pi*Complex.I : ℂ)
theorem pureColumnValue_node (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (exp : V →+ fieldRows E.total ℂ) (basis : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (p : Equiv.Perm (Fin n ⊕ T → ZMod N))
    (hp : ∀ v, label (p v) = vectorAct E T g (label v))
    (y : FullGrid (Fin n ⊕ T) N) {m : ℕ} (w : Q484.CompareFull.BoundedFrequency l m) :
    (∏ r, τ (pureColumnValue e label y r : F) ^ pureColumnFreq e ιe w r) =
      Complex.exp (pureColumnLinear e ιe w (fun j => (gridPoint
        (fullGridEquiv _ N (torusCenterPerm p y) ∘ ιe) j : ℂ))) := by
  rw [pureColumnLinear_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hv := congrArg (fun z : fieldRows E.total ℂ × Additive (T → ℂˣ) => (z.2.toMul r.2 : ℂ))
    (hlab (p (y.2.2 (e r.1))))
  rw [hp] at hv
  change σ (algebraMap F L (g (pureColumnValue e label y r : F))) =
    Complex.exp (((((p (y.2.2 (e r.1)) (.inr r.2)).val : ℤ) : ℂ) / N) * ω) at hv
  rw [hτ,hv,← Complex.exp_int_mul]
  congr 1
  simp only [Q484.FourierCut.gridPoint, Function.comp_apply,pureColumnIndex,Equiv.apply_symm_apply,
    fullGridEquiv_inr,gridBlockEquiv_inr,Complex.ofReal_div,Complex.ofReal_natCast,Int.cast_natCast]
  change _ = ω * (pureColumnFreq e ιe w r : ℂ) * (((p (y.2.2 (e r.1)) (.inr r.2)).val : ℂ) / N)
  ring

theorem pureColumnJet_shift (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T)) {m : ℕ} (w : Q484.CompareFull.BoundedFrequency l m)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (b : Fin n ⊕ T → ZMod N) (y : FullGrid (Fin n ⊕ T) N) :
    torusJet (pureColumnValue e label (markAddEquiv b y)) (pureColumnFreq e ιe w)
      (fun i => (pureColumnWeight e ιe w i : F)) =
    torusJet (pureColumnValue e label y) (pureColumnFreq e ιe w)
      (fun i => (pureColumnWeight e ιe w i : F)) := rfl

#print axioms pureColumnValue_node
#print axioms pureColumnJet_shift
end
end Q484.QuantTheta

