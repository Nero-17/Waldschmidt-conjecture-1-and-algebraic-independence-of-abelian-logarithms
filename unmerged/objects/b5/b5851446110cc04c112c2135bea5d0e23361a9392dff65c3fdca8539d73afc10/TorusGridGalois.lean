import Q484.MixedFull.TorusGridValue
import Q484.Mixed.Ordered

namespace Q484.Mixed
open Q484.Main Q484.Readout Q484.Geometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {U T : Type} [Fintype T] {d N : ℕ} [NeZero N]

def torusCenterPerm {I : Type} (p : Equiv.Perm (I → ZMod N)) :
    Equiv.Perm (FullGrid I N) where
  toFun x := (x.1, p x.2.1, fun j => p (x.2.2 j))
  invFun x := (x.1, p.symm x.2.1, fun j => p.symm (x.2.2 j))
  left_inv x := by simp
  right_inv x := by simp

variable {K L F : Type} [Field F] [Field K] [Field L] [Algebra K L] [Algebra K F]
    [Algebra F L] [IsScalarTower K F L] {A : AbelianVariety K} (E : VectorExtension A)
    {C : Type*} [AddCommGroup C]
    (expE : (U → ℂ) →+ C)
    (kE : schemePoints E.total (Over.mk (fieldSpecMap K L)) →+ C)
    (σ : L →+* ℂ) (label : (U ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T kE σ (vectorTower E T F L (label w)) =
      periodValue (complexProductExp expE) N w)

include hlab in
theorem torusGridValue_galois (hi : Function.Injective label)
    (ho : ∀ z, N • z = 0 → ∃ v, label v = z)
    (g : F ≃ₐ[K] F) (τ : F →+* ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x))) :
    ∃ p : Equiv.Perm (U ⊕ T → ZMod N),
      (∀ v, label (p v) = vectorAct E T g (label v)) ∧
      ∀ (ιe : Fin d ≃ Letter (U ⊕ T)) (a : T → ℤ) (y : FullGrid (U ⊕ T) N),
        Complex.exp (torusGridLinear ιe a
          (fun j => (Q484.FourierCut.gridPoint (fullGridEquiv _ N (torusCenterPerm p y) ∘ ιe) j : ℂ))) =
          ∏ r, τ ((label y.2.1).2.toMul r : F) ^ a r := by
  letI := vectorAction E T F
  let p : Equiv.Perm (U ⊕ T → ZMod N) := {
    toFun := torsionAction label hi ho g
    invFun := torsionAction label hi ho g⁻¹
    left_inv := by intro v; apply hi; rw [label_torsionAction, label_torsionAction, inv_smul_smul]
    right_inv := by intro v; apply hi; rw [label_torsionAction, label_torsionAction, smul_inv_smul] }
  have hp (v) : label (p v) = vectorAct E T g (label v) := label_torsionAction label hi ho g v
  refine ⟨p,hp,?_⟩
  intro ιe a y
  rw [torusGridValue E expE kE σ label hlab]
  change (∏ r, (σ.comp (algebraMap F L)) ((label (p y.2.1)).2.toMul r : F) ^ a r) = _
  rw [hp]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [hτ]
  rfl

#print axioms torusGridValue_galois
end
end Q484.Mixed
