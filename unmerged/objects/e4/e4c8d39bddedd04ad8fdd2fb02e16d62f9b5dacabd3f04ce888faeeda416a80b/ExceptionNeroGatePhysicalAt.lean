import Q484.Crystal.ExceptionNeroGatePhysical
namespace Q484.Crystal
open scoped Classical
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
theorem exceptionNeroGateOrderedAt (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i) :
    ∀ R U : Fin 4 → Fin 5 → ℂ,
    neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆
      neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c) →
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
  intro R U H
  intro Z hZ
  obtain ⟨h,r,e,b,count,tail,C,φ,mode,safe⟩ :=
    exceptionNeroJointSafe w hw R U ℓ c (fun i => 4*d i) (fun i => 3*d i) t k
      (fun ω i => by have := ht ω i; omega) Z hZ
  refine ⟨h,r,e,b,count,tail,C,φ,mode,?_⟩
  intro tag N σ
  exact ⟨(safe tag N σ).1, (safe tag N σ).2.trans (Submodule.span_le.mpr H)⟩

#print axioms exceptionNeroGateOrderedAt

theorem exceptionNeroGatePhysicalAt (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i) :
    ∀ R U : Fin 4 → Fin 5 → ℂ,
    neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U ⊆
      neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c) →
    ∀ Z ∈ neroJointRows ℓ c (fun i => 4*d i) (fun i => 3*d i) t k w R U,
    ∃ h r e b : I → ℕ, (∀ i, (e i=0 ∨ e i=2) ∧ 4*h i+4*r i+e i+2*b i=4*d i) ∧
    ∃ (tail : I → Fin 4) (C : Ω → ℂ) (φ : Ω → ∀ a : NeroJointParts h r,
      ((Fin (neroJointSizes h r e a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ),
    (∀ ω a, φ ω a ∈ neroModeSpace (neroConcreteNormalize (neroConcreteP w))
      (neroConcreteNormalize (neroConcreteQ w)) (neroActiveTag (e a.1) (tail a.1) a.2)) ∧
    ∀ (tag : NeroJointPairs b → Fin 4) (N : ℕ)
      (σ : (Σ a : NeroJointParts h r ⊕ NeroJointPairs b,
        Fin (neroPadSize (neroJointSizes h r e) a)) ≃ Fin N),
      let port : NeroJointParts h r ⊕ NeroJointPairs b → I := Sum.elim Sigma.fst Sigma.fst
      let row := ∑ ω, C ω • neroBlockRow σ (neroPadRows w tag (φ ω))
      let T := LinearMap.range (neroOrderedRead
        (fun (_ : Unit) j => port (σ.symm j).1) (fun _ => row))
      let active : ∀ a : NeroJointParts h r, Fin (neroJointSizes h r e a) → Fin 4 :=
        fun a => neroActiveTag (e a.1) (tail a.1) a.2
      let p := neroConcreteNormalize (neroConcreteP w)
      let q := neroConcreteNormalize (neroConcreteQ w)
      Z ∈ T ∧ T ≤ neroGateSpan (fun i => 3*d i) (neroPolarFunction t k ℓ c) ∧
      ∃ coeff : (∀ a : NeroJointParts h r ⊕ NeroJointPairs b,
          NeroBalanced (neroPadSize (neroJointSizes h r e) a)) → ℂ,
      ∀ (s : I → ℂ), (∀ i, s i ≠ 0) →
      ∀ (B : I → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ)
        (A : I → Matrix (Fin 2) (Fin 2) ℂ) (X : I → NeroSL ℂ),
      (∀ i l, B i l * A i = !![s i,0;0,(s i)⁻¹] * (neroModeMatrix p q l * (X i).val)) →
      ∀ x : (Fin N → Fin 2) → ℂ,
      (∑ u, coeff u * ∑ col : Fin N → Fin 2, x col * ∏ a, ∏ j,
        (B (port a) (neroPadTag active tag a j) * A (port a))
          ((u a).val j) (col (σ ⟨a,j⟩))) =
      row (neroGridAction (fun j => port (σ.symm j).1) X x) := by
  intro R U hrows
  have H := exceptionNeroGateOrderedAt w hw ℓ c d t k ht et hk R U hrows
  intro Z hZ
  obtain ⟨h,r,e,b,count,tail,C,φ,mode,safe⟩ := H Z hZ
  refine ⟨h,r,e,b,count,tail,C,φ,mode,?_⟩
  intro tag N σ
  refine ⟨(safe tag N σ).1,(safe tag N σ).2,?_⟩
  exact exceptionNeroModeTrue (m:=neroJointSizes h r e) σ
    (Sum.elim Sigma.fst Sigma.fst) w
    (fun a => neroActiveTag (e a.1) (tail a.1) a.2) tag C φ mode

#print axioms exceptionNeroGatePhysicalAt

end Q484.Crystal
