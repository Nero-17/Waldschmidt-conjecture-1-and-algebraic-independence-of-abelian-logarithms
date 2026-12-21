import Q484.Unnumbered.SixOutside
import Q484.MovingCompare.Spaces

namespace Q484.Tensor
open Q484.Stopping Q484.MovingCompare

theorem appALatticeJoinN6 {κ : Type} {n N : ℕ}
    (e : Option κ ≃ Fin 3 × Fin 3)
    (W : Submodule ℚ (Fin 3 × Fin 3 → ℚ))
    (v : Fin n → lattice W)
    (X : Option κ → ℤ)
    (hx : sepInSpan (fun j i => (v j).val (e i)) X) :
    (fun i => (X (e.symm i) : ZMod N)) ∈
      (lattice W).toAddSubgroup.map (reduceIntegral N) := by
  obtain ⟨d,hd,hs⟩ := hx
  let P : (Option κ → ℤ) →ₗ[ℤ] (Fin 3 × Fin 3 → ℤ) :=
    { toFun := fun x i => x (e.symm i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub : Submodule.span ℤ (Set.range (fun j i => (v j).val (e i))) ≤
      (lattice W).comap P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change (fun i => (v j).val (e (e.symm i))) ∈ lattice W
    simpa only [Equiv.apply_symm_apply] using (v j).property
  have hm : P (d • X) ∈ lattice W := hsub hs
  rw [map_smul] at hm
  change (fun i => ((d • P X) i : ℚ)) ∈ W at hm
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hq : (d : ℚ) • (fun i => (P X i : ℚ)) ∈ W := by
    simpa only [Pi.smul_def, smul_eq_mul, Int.cast_mul] using hm
  have hw : P X ∈ lattice W := by
    change (fun i => (P X i : ℚ)) ∈ W
    simpa only [inv_smul_smul₀ hd'] using W.smul_mem (d : ℚ)⁻¹ hq
  exact ⟨P X, hw, rfl⟩

theorem appASixOutsideN6 {κ : Type} [Fintype κ] [DecidableEq κ]
    {N n : ℕ} [NeZero N] (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (W : Submodule ℚ (Fin 3 × Fin 3 → ℚ)) (v : Fin n → lattice W)
    (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (h : Matrix (Fin 3) (Fin 3) ℂ) (hs : h.transpose = h) (hc : sepConditioned S h)
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔
      (lattice W).toAddSubgroup.map (reduceIntegral N)).index) :
    let a := fun j i => (v j).val (e i)
    integralForm ℂ (Pi.single (none : Option κ) 1) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) ∨
      ∃ t, integralForm ℂ (sampleFive e t) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) :=
  six_outside_span e he (fun j i => (v j).val (e i)) S _
    (appALatticeJoinN6 (N := N) e W v) h hs hc g M hg hi

#print axioms appALatticeJoinN6
#print axioms appASixOutsideN6
end Q484.Tensor
