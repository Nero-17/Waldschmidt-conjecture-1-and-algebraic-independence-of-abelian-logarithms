import Q484.Crystal.ExceptionNeroFourOrdered

namespace Q484.Crystal
noncomputable section
variable {D I Ω : Type} [Fintype D] [DecidableEq D] [Fintype Ω]
    {N : ℕ} {m : D → ℕ} (e : (Σ a, Fin (m a)) ≃ Fin N)

def neroBlockRow (φ : ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ) :
    ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ r : ∀ a, Fin (m a) → Fin 2, (∏ a, φ a (Pi.single (r a) 1)) •
    LinearMap.proj (fun j => r (e.symm j).1 (e.symm j).2)

theorem neroBlockRow_apply (φ : ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (v : Fin N → Fin 2 → ℂ) :
    neroBlockRow e φ (fun r => ∏ j, v j (r j)) =
      ∏ a, φ a (fun s => ∏ k, v (e ⟨a,k⟩) (s k)) := by
  let x (a : D) (s : Fin (m a) → Fin 2) := ∏ k, v (e ⟨a,k⟩) (s k)
  have expan (a : D) : φ a (x a) = ∑ s, φ a (Pi.single s 1) * x a s := by
    have eq : (∑ s, x a s • (Pi.single s 1 : (Fin (m a) → Fin 2) → ℂ)) = x a := by
      funext s
      simp [Finset.sum_apply, Pi.single_apply]
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg (φ a) eq.symm
  change _ = ∏ a, φ a (x a)
  simp_rw [expan]
  rw [Fintype.prod_sum (fun a s => φ a (Pi.single s 1) * x a s)]
  simp only [neroBlockRow, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, Finset.prod_mul_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← e.prod_comp (fun j => v j (r (e.symm j).1 (e.symm j).2)), Fintype.prod_sigma]
  have hr (b : Σ a, Fin (m a)) :
      r (e.symm (e b)).1 (e.symm (e b)).2 = r b.1 b.2 :=
    congrArg (fun u : Σ a, Fin (m a) => r u.1 u.2) (e.symm_apply_apply b)
  simp only [hr,x]

theorem exceptionNeroOrderedBlocks (port : Fin N → I) (v : Fin N → Fin 2 → ℂ)
    (c : Ω → ℂ) (φ : Ω → ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ) :
    (fun g : I → NeroSL ℂ => ∑ ω, c ω * ∏ a, φ ω a (fun s =>
      ∏ k, (g (port (e ⟨a,k⟩))).val.mulVec (v (e ⟨a,k⟩)) (s k))) ∈
      LinearMap.range (neroOrderedRead (fun _ : Unit => port)
        (fun _ => ∑ ω, c ω • neroBlockRow e (φ ω))) := by
  have h := exceptionNeroOrderedPure (fun _ : Unit => port)
    (fun _ => ∑ ω, c ω • neroBlockRow e (φ ω)) () v
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    neroBlockRow_apply] using h

#print axioms exceptionNeroOrderedBlocks
end
end Q484.Crystal
