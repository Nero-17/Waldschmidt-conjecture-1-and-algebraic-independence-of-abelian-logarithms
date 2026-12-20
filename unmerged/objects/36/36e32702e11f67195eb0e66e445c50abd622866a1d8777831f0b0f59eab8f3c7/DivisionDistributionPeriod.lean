import Q484.HeightFull.DivisionDistribution

namespace Q484.Height
open Filter Topology
open scoped Classical
noncomputable section

variable {T G : Type} [Fintype T] [AddCommGroup G]

/-- The zeta function is extended at each simple pole by its constant
Laurent coefficient. A complete set of torsion lifts counts each pole once. -/
theorem division_zeta_liouville (N : ℕ) (hN : 0 < N)
    (card : Fintype.card T = N^2) (ζ : ℂ → ℂ) (v : T → ℂ)
    (u : ℂ →+ G) (Λ η : ℤ × ℤ →+ ℂ)
    (period : ∀ w a, ζ (w + Λ a) = ζ w + η a)
    (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + Λ a)
    (smooth : ∀ z, u z ≠ 0 → DifferentiableAt ℂ ζ z)
    (pole : ∀ z, u z = 0 → DifferentiableAt ℂ (fun w => ζ w - (w-z)⁻¹) z)
    (torsion : ∀ i, N • u (v i) = 0)
    (cover : ∀ g : G, N • g = 0 → ∃! i, u (v i) = g) :
    ∀ z, (∑ i, ζ (z+v i)) - (N:ℂ)*ζ (N*z) = (∑ i, ζ (v i)) - (N:ℂ)*ζ 0 := by
  let F := fun z : ℂ => (∑ i, ζ (z+v i)) - (N:ℂ)*ζ (N*z)
  have nonzero : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have cancel (z : ℂ) (i : T) (hi : u (z+v i) = 0) (hz : u (N*z) = 0) :
      DifferentiableAt ℂ (fun w => ζ (w+v i) - (N:ℂ)*ζ (N*w)) z := by
    have a := (pole _ hi).comp z (differentiableAt_id.add_const (v i))
    have b := ((pole _ hz).comp z (differentiableAt_id.const_mul (N:ℂ))).const_mul (N:ℂ)
    refine (a.sub b).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply,Function.comp_apply,id_eq,add_sub_add_right_eq_sub,
      ← mul_sub,mul_inv_rev]
    field_simp
    <;> ring
  have entire : Differentiable ℂ F := by
    intro z
    have hz : u (N*z) = N • u z := by rw [← nsmul_eq_mul,map_nsmul]
    by_cases h : u (N*z) = 0
    · obtain ⟨i,hi,uniq⟩ := cover (-u z) (by rw [smul_neg,← hz,h,neg_zero])
      have e : u (z+v i) = 0 := by rw [map_add,hi,add_neg_cancel]
      have d : DifferentiableAt ℂ (fun w => ∑ j ∈ Finset.univ.erase i, ζ (w+v j)) z := by
        apply DifferentiableAt.fun_sum
        intro j hj
        have he : u (z+v j) ≠ 0 := by
          intro hj'
          rw [map_add] at hj'
          exact (Finset.mem_erase.mp hj).1 (uniq j (eq_neg_of_add_eq_zero_right hj'))
        exact (smooth _ he).comp z (differentiableAt_id.add_const _)
      refine (d.add (cancel z i e h)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp only [F,Pi.add_apply,← add_sub_assoc,Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    · have d : DifferentiableAt ℂ (fun w => ∑ j, ζ (w+v j)) z := by
        apply DifferentiableAt.fun_sum
        intro j _
        have he : u (z+v j) ≠ 0 := by
          intro e
          have a := congrArg (fun x : G => N • x) e
          simp only [map_add,smul_add,torsion,add_zero,smul_zero] at a
          exact h (hz.trans a)
        exact (smooth _ he).comp z (differentiableAt_id.add_const _)
      exact d.sub (((smooth _ h).comp z (differentiableAt_id.const_mul (N:ℂ))).const_mul (N:ℂ))
  have per (z : ℂ) (a : ℤ × ℤ) : F (z+Λ a) = F z := by
    have p (i : T) : ζ (z+Λ a+v i) = ζ (z+v i) + η a := by rw [add_right_comm,period]
    have e : (N:ℂ)*(z+Λ a) = N*z+Λ (N • a) := by rw [map_nsmul,nsmul_eq_mul,mul_add]
    simp only [F,p,e,period]
    rw [map_nsmul]
    simp only [nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,card,Nat.cast_pow]
    ring
  obtain ⟨C,hC,coverC⟩ := fund
  have bounded : Bornology.IsBounded (Set.range F) := by
    apply (hC.image entire.continuous).isBounded.subset
    rintro _ ⟨w,rfl⟩
    obtain ⟨z,hz,a,rfl⟩ := coverC w
    exact ⟨z,hz,(per z a).symm⟩
  intro z
  simpa [F] using entire.apply_eq_apply_of_bounded bounded z 0

end
end Q484.Height

