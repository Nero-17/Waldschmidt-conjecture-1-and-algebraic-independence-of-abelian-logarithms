import Q484.QuantFull.PureColumn
open CategoryTheory
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Matrix Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.FourierCut
open Q484.ChartPhysical Q484.CompareFull
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n dim l N m : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] {A : AbelianVariety K} {E : VectorExtension A}
    {C : Type*} [AddCommGroup C]
local notation "ω" => (2*Real.pi*Complex.I : ℂ)

theorem pureColumnSource (E : VectorExtension A) (expE : (Fin n → ℂ) →+ C)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (σ : L →+* ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
      periodValue (complexProductExp expE) N w)
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (w : BoundedFrequency l m)
    (Q : vectorPoints E T F)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (g : F ≃ₐ[K] F) (τ : F →+* ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (y : FullGrid (Fin n ⊕ T) N) :
    letI := vectorAction E T F
    (∏ p, τ (pureColumnValue e label y p : F) ^ pureColumnFreq e ιe w p) =
      Complex.exp (pureColumnLinear e ιe w (fun j => (gridPoint
        (fullGridEquiv _ N (fullGridPerm label hi ho Q hf g y) ∘ ιe) j : ℂ))) := by
  letI := vectorAction E T F
  let x := fullGridPerm label hi ho Q hf g y
  rw [pureColumnLinear_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hb := congrArg (fun u : vectorPoints E T F => (u.2.toMul p.2 : F))
    (sourceBlock Q label hi ho hf g y (some (e p.1)))
  change g (pureColumnValue e label y p : F) = ((label (x.2.2 (e p.1))).2.toMul p.2 : F) at hb
  have hv := congrArg (fun z : C × Additive (T → ℂˣ) => (z.2.toMul p.2 : ℂ)) (hlab (x.2.2 (e p.1)))
  change σ (algebraMap F L ((label (x.2.2 (e p.1))).2.toMul p.2 : F)) =
    Complex.exp (((((x.2.2 (e p.1) (.inr p.2)).val : ℤ) : ℂ) / N) * ω) at hv
  rw [hτ,hb,hv,← Complex.exp_int_mul]
  congr 1
  simp only [Q484.FourierCut.gridPoint, Function.comp_apply,pureColumnIndex,Equiv.apply_symm_apply,
    fullGridEquiv_inr,gridBlockEquiv_inr,Complex.ofReal_div,Complex.ofReal_natCast,Int.cast_natCast]
  change _ = ω * (pureColumnFreq e ιe w p : ℂ) * (((x.2.2 (e p.1) (.inr p.2)).val : ℂ) / N)
  ring

#print axioms pureColumnSource
end
end Q484.QuantTheta
