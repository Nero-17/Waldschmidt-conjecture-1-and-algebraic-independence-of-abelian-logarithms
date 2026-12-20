import Q484.Crystal.ExceptionNeroOrderedJoint
namespace Q484.Crystal

theorem exceptionNeroPureAll {I : Type} {N : ℕ} (port : Fin N → I)
    (φ : ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (S : Submodule ℂ ((I → NeroSL ℂ) → ℂ))
    (pure : ∀ v : Fin N → Fin 2 → ℂ,
      (fun g : I → NeroSL ℂ => φ (fun r => ∏ j, (g (port j)).val.mulVec (v j) (r j))) ∈ S)
    (x : (Fin N → Fin 2) → ℂ) :
    (fun g : I → NeroSL ℂ => φ (neroGridAction port g x)) ∈ S := by
  let T : ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ((I → NeroSL ℂ) → ℂ) :=
    LinearMap.pi fun g => φ.comp (neroGridAction port g)
  have basis (r : Fin N → Fin 2) : T (Pi.single r 1) ∈ S := by
    let v (j : Fin N) : Fin 2 → ℂ := Pi.single (r j) 1
    have eq : (Pi.single r 1 : (Fin N → Fin 2) → ℂ) = fun s => ∏ j, v j (s j) := by
      funext s
      by_cases h : s = r
      · subst s
        simp [v]
      obtain ⟨j,hj⟩ := not_forall.mp (mt funext h)
      rw [Pi.single_eq_of_ne h]
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (Pi.single_eq_of_ne hj _)).symm
    rw [eq]
    have ht : T (fun s => ∏ j, v j (s j)) =
        fun g : I → NeroSL ℂ => φ (fun r => ∏ j, (g (port j)).val.mulVec (v j) (r j)) :=
      funext fun g => congrArg φ (exceptionNeroOrderedProduct port g v)
    rw [ht]
    exact pure v
  have expan : (∑ r, x r • (Pi.single r 1 : (Fin N → Fin 2) → ℂ)) = x := by
    funext r
    simp [Finset.sum_apply,Pi.single_apply]
  change T x ∈ S
  rw [← expan,map_sum]
  exact Submodule.sum_mem _ fun r _ => by rw [map_smul]; exact S.smul_mem _ (basis r)

#print axioms exceptionNeroPureAll
end Q484.Crystal

