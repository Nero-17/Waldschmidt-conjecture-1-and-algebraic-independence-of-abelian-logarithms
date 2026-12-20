import Q484.Crystal.ExceptionNeroJointWord
import Q484.Crystal.ExceptionNeroFreeAll
import Q484.Crystal.ExceptionNeroPadSafe
namespace Q484.Crystal
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]
open Classical in
theorem exceptionNeroJointSafe (w : ℂ) (hw : w^2 = -3) (R U : Fin 4 → Fin 5 → ℂ)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (n M : I → ℕ) (t k : Ω → I → ℕ) (ht : ∀ ω i, t ω i + M i ≤ n i)
    (Z : (I → NeroSL ℂ) → ℂ) (hZ : Z ∈ neroJointRows ℓ c n M t k w R U) :
    ∃ h r e b : I → ℕ, (∀ i, (e i=0 ∨ e i=2) ∧ 4*h i+4*r i+e i+2*b i=n i) ∧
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
      Z ∈ T ∧ T ≤ Submodule.span ℂ (neroJointRows ℓ c n M t k w R U) := by
  obtain ⟨t₀,k₀,⟨ω₀,ht₀,hk₀⟩,m,hm,em,f,hf,rfl⟩ := hZ
  have bd (i : I) : t₀ i + m i ≤ n i := by
    rw [← ht₀]
    exact (Nat.add_le_add_left (hm i) _).trans (ht ω₀ i)
  choose h r e b sm count tail A φ u hφ hu safe using fun i =>
    exceptionNeroFreeAll i (fun ω => ℓ ω i) (n i) (t₀ i) (M i) (m i) (bd i)
      (neroConcreteNormalize (neroConcreteP w)) (neroConcreteNormalize (neroConcreteQ w))
      R U (f i) (hf i)
  let C := fun ω => (if t ω = t₀ ∧ k ω = k₀ then c ω else 0) * ∏ i, A i ω
  let Φ := fun ω (a : NeroJointParts h r) => φ a.1 ω a.2
  refine ⟨h,r,e,b,fun i => ⟨sm i,count i⟩,tail,C,Φ,fun ω a => hφ a.1 ω a.2,?_⟩
  intro tag N σ
  constructor
  · have H := exceptionNeroOrderedPad (m:=neroJointSizes h r e) w hw tag σ
      (Sum.elim Sigma.fst Sigma.fst) (fun a => u a.1 a.2) C Φ
    convert H using 1
    funext g
    change (∑ ω, (if t ω = t₀ ∧ k ω = k₀ then c ω else 0) * (∏ i, f i) (ω,g)) = _
    simp only [Finset.prod_apply, hu, Finset.prod_mul_distrib, C, Φ, Fintype.prod_sigma,
      Sum.elim_inl, mul_assoc]
    <;> rfl
  · apply exceptionNeroPadSafe (m:=neroJointSizes h r e) w hw tag σ
      (Sum.elim Sigma.fst Sigma.fst) C Φ
    intro x
    apply Submodule.subset_span
    refine ⟨t₀,k₀,⟨ω₀,ht₀,hk₀⟩,m,hm,em,(fun i z => A i z.1 * ∏ j, φ i z.1 j (fun r => ∏ l, (z.2 i).val.mulVec (x ⟨i,j⟩ l) (r l))),fun i => safe i (fun j => x ⟨i,j⟩),?_⟩
    funext g
    change _ = ∑ ω, (if t ω = t₀ ∧ k ω = k₀ then c ω else 0) *
      (∏ i, fun z : Ω × (I → NeroSL ℂ) => A i z.1 * ∏ j, φ i z.1 j
        (fun r => ∏ l, (z.2 i).val.mulVec (x ⟨i,j⟩ l) (r l))) (ω,g)
    simp only [Finset.sum_apply,Finset.prod_apply,Finset.prod_mul_distrib,
      C,Φ,Fintype.prod_sigma,Sum.elim_inl,mul_assoc]
    <;> rfl

#print axioms exceptionNeroJointSafe
end
end Q484.Crystal




