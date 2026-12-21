import Q484.Crystal.ExceptionNeroJointSafe
import Q484.Crystal.ExceptionNeroGateAtFour

namespace Q484.Crystal
open scoped Classical
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

theorem exceptionNeroGateOrdered (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i) :
    ∃ R U : Fin 4 → Fin 5 → ℂ,
    ∀ Z ∈ neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U,
    ∃ h r e b : I → ℕ, (∀ i, (e i=0 ∨ e i=2) ∧ 4*h i+4*r i+e i+2*b i=4*d i) ∧
    ∃ (tail : I → Fin 4) (C : Ω → ℂ) (φ : Ω → ∀ a : NeroJointParts h r,
      ((Fin (neroJointSizes h r e a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ),
    (∀ ω a, φ ω a ∈ neroModeSpace (neroConcreteNormalize (neroConcreteP w))
      (neroConcreteNormalize (neroConcreteQ w)) (neroActiveTag (e a.1) (tail a.1) a.2)) ∧
    ∀ (tag : NeroJointPairs b → Fin 4) (N : ℕ)
      (σ : (Σ a : NeroJointParts h r ⊕ NeroJointPairs b,
        Fin (neroPadSize (neroJointSizes h r e) a)) ≃ Fin N),
      let T := LinearMap.range (neroOrderedRead
        (fun (_ : Unit) j => Sum.elim Sigma.fst Sigma.fst (σ.symm j).1)
        (fun _ => ∑ ω, C ω • neroBlockRow σ (neroPadRows w tag (φ ω))))
      Z ∈ T ∧ T ≤ neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c) := by
  obtain ⟨R,U,H⟩ := exceptionNeroGateAtFour w hw ℓ c d t k ht et hk
  refine ⟨R,U,?_⟩
  intro Z hZ
  obtain ⟨h,r,e,b,count,tail,C,φ,mode,safe⟩ :=
    exceptionNeroJointSafe w hw R U ℓ c (fun i => 4*d i) (fun i => 3*d i) t k
      (fun ω i => by have := ht ω i; omega) Z hZ
  refine ⟨h,r,e,b,count,tail,C,φ,mode,?_⟩
  intro tag N σ
  exact ⟨(safe tag N σ).1, (safe tag N σ).2.trans (Submodule.span_le.mpr H)⟩

#print axioms exceptionNeroGateOrdered
end Q484.Crystal
