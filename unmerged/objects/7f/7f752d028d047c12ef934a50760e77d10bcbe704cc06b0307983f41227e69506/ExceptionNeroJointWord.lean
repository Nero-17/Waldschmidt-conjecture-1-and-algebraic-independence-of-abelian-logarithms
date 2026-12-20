import Q484.Crystal.ExceptionNeroFreeOrdered
namespace Q484.Crystal
noncomputable section
variable {I Ω : Type} [Fintype I] [DecidableEq I] [Fintype Ω]

abbrev NeroJointParts (h k : I → ℕ) := Σ i, (Fin (h i) ⊕ Fin (k i)) ⊕ Unit
abbrev NeroJointPairs (b : I → ℕ) := Σ i, Fin (b i)
def neroJointSizes (h k e : I → ℕ) (a : NeroJointParts h k) :=
  neroActiveSize (h:=h a.1) (k:=k a.1) (e a.1) a.2

open Classical in
theorem exceptionNeroJointWord (w : ℂ) (hw : w^2 = -3) (R U : Fin 4 → Fin 5 → ℂ)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (n M : I → ℕ) (t k : Ω → I → ℕ) (ht : ∀ ω i, t ω i + M i ≤ n i)
    (Z : (I → NeroSL ℂ) → ℂ) (hZ : Z ∈ neroJointRows ℓ c n M t k w R U) :
    ∃ h r e b : I → ℕ, (∀ i, (e i=0 ∨ e i=2) ∧ 4*h i+4*r i+e i+2*b i=n i) ∧
    ∃ (C : Ω → ℂ) (φ : Ω → ∀ a : NeroJointParts h r,
      ((Fin (neroJointSizes h r e a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ),
    ∀ (tag : NeroJointPairs b → Fin 4) (N : ℕ)
      (σ : (Σ a : NeroJointParts h r ⊕ NeroJointPairs b,
        Fin (neroPadSize (neroJointSizes h r e) a)) ≃ Fin N),
      Z ∈ LinearMap.range (neroOrderedRead
        (fun (_ : Unit) j => Sum.elim Sigma.fst Sigma.fst (σ.symm j).1)
        (fun _ => ∑ ω, C ω • neroBlockRow σ (neroPadRows w tag (φ ω)))) := by
  obtain ⟨t₀,k₀,⟨ω₀,ht₀,_⟩,m,hm,_,f,hf,rfl⟩ := hZ
  have bd (i : I) : t₀ i + m i ≤ n i := by
    rw [← ht₀]
    exact (Nat.add_le_add_left (hm i) _).trans (ht ω₀ i)
  choose h r e b sm count A φ u hu using fun i =>
    exceptionNeroFreeOrdered i (fun ω => ℓ ω i) (n i) (t₀ i) (M i) (m i) (bd i)
      (neroConcreteNormalize (neroConcreteP w)) (neroConcreteNormalize (neroConcreteQ w))
      R U (f i) (hf i)
  let C := fun ω => (if t ω = t₀ ∧ k ω = k₀ then c ω else 0) * ∏ i, A i ω
  let Φ := fun ω (a : NeroJointParts h r) => φ a.1 ω a.2
  refine ⟨h,r,e,b,fun i => ⟨sm i,count i⟩,C,Φ,?_⟩
  intro tag N σ
  have H := exceptionNeroOrderedPad (m:=neroJointSizes h r e) w hw tag σ
    (Sum.elim Sigma.fst Sigma.fst) (fun a => u a.1 a.2) C Φ
  convert H using 1
  funext g
  change (∑ ω, (if t ω = t₀ ∧ k ω = k₀ then c ω else 0) * (∏ i, f i) (ω,g)) = _
  simp only [Finset.prod_apply, hu, Finset.prod_mul_distrib, C, Φ, Fintype.prod_sigma,
    Sum.elim_inl, mul_assoc]
  <;> rfl

#print axioms exceptionNeroJointWord
end
end Q484.Crystal
