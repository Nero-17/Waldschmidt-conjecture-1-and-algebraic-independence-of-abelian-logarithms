import Q484.Crystal.ExceptionNeroOrderedJoint
namespace Q484.Crystal
noncomputable section

def neroTensorRow {N : ℕ} (a : Fin N → Fin 2 → ℂ) :
    ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ r : Fin N → Fin 2, (∏ j, a j (r j)) • LinearMap.proj r

theorem neroTensorRow_apply {N : ℕ} (a v : Fin N → Fin 2 → ℂ) :
    neroTensorRow a (fun r => ∏ j, v j (r j)) =
      ∏ j, ∑ b, a j b * v j b := by
  rw [Fintype.prod_sum (fun j b => a j b * v j b)]
  simp only [neroTensorRow, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, Finset.prod_mul_distrib]

def neroFourRow (p q : Fin 4 → ℂ × ℂ) (c : Fin 5 → ℂ) :
    ((Fin 4 → Fin 2) → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i, c i • neroTensorRow (let t := exceptionFourChoices p q i
    let v : ℂ × ℂ → Fin 2 → ℂ := fun u => ![u.1,u.2]
    ![v t.1,v t.2.1,v t.2.2.1,v t.2.2.2])

theorem exceptionNeroFourRow (p q : Fin 4 → ℂ × ℂ) (c : Fin 5 → ℂ)
    (v : Fin 4 → Fin 2 → ℂ) :
    neroFourRow p q c (fun r => ∏ j, v j (r j)) = fourPolarRead p q c v := by
  simp only [neroFourRow, LinearMap.sum_apply, LinearMap.smul_apply,
    neroTensorRow_apply, fourPolarRead]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Fin.prod_univ_succ, Fin.sum_univ_two, fourPolarWord, exceptionFourLinear, mul_assoc]

theorem exceptionNeroFourOrdered {I : Type} (i : I) (p q : Fin 4 → ℂ × ℂ)
    (c : Fin 5 → ℂ) (v : Fin 4 → Fin 2 → ℂ) :
    (fun g : I → NeroSL ℂ => fourPolarRead p q c (fun j => (g i).val.mulVec (v j))) ∈
      LinearMap.range (neroOrderedRead (fun (_ : Unit) (_ : Fin 4) => i)
        (fun _ => neroFourRow p q c)) := by
  have h := exceptionNeroOrderedPure (fun (_ : Unit) (_ : Fin 4) => i)
    (fun _ => neroFourRow p q c) () v
  simpa only [exceptionNeroFourRow] using h

#print axioms exceptionNeroFourOrdered
end
end Q484.Crystal
