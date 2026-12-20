import Q484.QuantFull.MixedSourceCenter
import Q484.QuantFull.TorusReceive
import Q484.MixedFull.MarkedDirections
import Q484.MixedFull.JetProductSeries

open CategoryTheory
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Matrix Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.FourierCut
noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {n d N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] {A : AbelianVariety K}
    {C : Type*} [AddCommGroup C]

def sourceTorusLinear (e : Fin d ≃ Letter (Fin n ⊕ T)) (a : T → ℤ)
    (z : Fin n ⊕ T → ℂ) : (Fin d → ℂ) →L[ℂ] ℂ :=
  torusGridLinear e a + (∑ r, (a r : ℂ) * z (.inr r)) • markLinear e

theorem sourceTorusValue (E : VectorExtension A) (expE : (Fin n → ℂ) →+ C)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (σ : L →+* ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
      periodValue (complexProductExp expE) N w)
    (e : Fin d ≃ Letter (Fin n ⊕ T)) (a : T → ℤ) (z : Fin n ⊕ T → ℂ)
    (Q : vectorPoints E T F)
    (hQ : ∀ r, Complex.exp (z (.inr r) / N) = σ (algebraMap F L (Q.2.toMul r : F)))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (g : F ≃ₐ[K] F) (τ : F →+* ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (y : FullGrid (Fin n ⊕ T) N) :
    letI := vectorAction E T F
    (∏ r, τ (gridTorus label Q y r : F) ^ a r) =
      Complex.exp (sourceTorusLinear e a z (fun j => (gridPoint
        (fullGridEquiv _ N (fullGridPerm label hi ho Q hf g y) ∘ e) j : ℂ))) := by
  letI := vectorAction E T F
  let p := fullGridPerm label hi ho Q hf g y
  let f := σ.comp (algebraMap F L)
  have hx (r : T) : τ (gridTorus label Q y r : F) =
      f (Q.2.toMul r : F) ^ p.1.val * f ((label p.2.1).2.toMul r : F) := by
    have h := congrArg (fun u : vectorPoints E T F => (u.2.toMul r : F))
      (sourceBlock Q label hi ho hf g y none)
    rw [hτ]
    change f (g (gridTorus label Q y r : F)) = _
    change g (gridTorus label Q y r : F) =
      (↑(Q.2.toMul r ^ p.1.val * (label p.2.1).2.toMul r) : F) at h
    rw [h, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  rw [sourceTorusLinear, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, markLinear_center, Complex.exp_add, torusGridValue E expE kE σ label hlab,
    Finset.sum_mul, Complex.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [hx, mul_zpow, mul_comm]
  congr 1
  change (f (Q.2.toMul r : F) ^ p.1.val) ^ a r =
    Complex.exp ((a r : ℂ) * z (.inr r) * ((p.1.val : ℂ) / N))
  rw [show (a r : ℂ) * z (.inr r) * ((p.1.val : ℂ) / N) =
    (a r : ℂ) * ((p.1.val : ℂ) * (z (.inr r) / N)) by ring,
    Complex.exp_int_mul, Complex.exp_nat_mul, hQ]
  rfl

local notation "ω" => (2*Real.pi*Complex.I : ℂ)

theorem sourceTorusDirections (e : Fin d ≃ Letter (Fin n ⊕ T)) (a : T → ℤ)
    (Ψ : Matrix (Fin n) (Fin n) ℂ) (z : Fin n ⊕ T → ℂ) :
    let M := ((periodDiagonal ω (ω • period Ψ ω⁻¹) * jetMatrix z).submatrix e e)ᵀ
    ∀ i, sourceTorusLinear e a z (symbolDirections M i) = (gridWeight e a i : ℂ) := by
  intro M i
  obtain ⟨hs,hl⟩ := markedDirections e a Ψ z
  rw [sourceTorusLinear, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hs, hl]
  split <;> simp

theorem sourceTorusSeries (τ : F →+* ℂ) (y : T → Fˣ) (e : Fin d ≃ Letter (Fin n ⊕ T))
    (a : T → ℤ) (z : Fin n ⊕ T → ℂ) (v : Fin d → Fin d → ℂ) (c : Fin d → ℂ)
    (hv : ∀ i, sourceTorusLinear e a z (v i) = (gridWeight e a i : ℂ))
    (hphase : (∏ r, τ (y r : F) ^ a r) = Complex.exp (sourceTorusLinear e a z c))
    (w : Fin d → ℂ) :
    HasSum (fun k => τ (torusJet y a (fun i => (gridWeight e a i : F)) k) * ∏ i, w i ^ k i)
      (Complex.exp (sourceTorusLinear e a z (c + ∑ i, w i • v i))) := by
  rw [map_add, Complex.exp_add, ← hphase, map_sum]
  simpa only [map_smul, smul_eq_mul, hv, map_intCast, mul_comm] using
    torusJet_hasSum τ y a (fun i => (gridWeight e a i : F)) w

theorem sourceTorusJet (τ : F →+* ℂ) (y : T → Fˣ) (e : Fin d ≃ Letter (Fin n ⊕ T))
    (a : T → ℤ) (z : Fin n ⊕ T → ℂ) (v : Fin d → Fin d → ℂ) (c : Fin d → ℂ)
    (hv : ∀ i, sourceTorusLinear e a z (v i) = (gridWeight e a i : ℂ))
    (hphase : (∏ r, τ (y r : F) ^ a r) = Complex.exp (sourceTorusLinear e a z c))
    (k : Fin d → ℕ) :
    τ (torusJet y a (fun i => (gridWeight e a i : F)) k) =
      holoMultiDeriv v k (fun x => Complex.exp (sourceTorusLinear e a z x)) c /
        ∏ i, ((k i).factorial : ℂ) := by
  simpa only [one_mul] using torusJet_holo τ y a (fun i => (gridWeight e a i : F))
    v 1 (sourceTorusLinear e a z) c (by simpa using hphase) (fun i => by rw [hv,map_intCast]) k

end
end Q484.QuantTheta
