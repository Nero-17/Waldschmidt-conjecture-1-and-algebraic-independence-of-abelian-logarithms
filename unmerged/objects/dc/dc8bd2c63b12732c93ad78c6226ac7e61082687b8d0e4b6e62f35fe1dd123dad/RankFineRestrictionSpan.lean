import Q484.HeightFull.RankFineRestrictionBasis

namespace Q484.Height
variable {I J G F K L W : Type} [LinearOrder I] [LinearOrder J] [Fintype J] [Nonempty J]
    [Field K] [Field F] [Field L] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]

theorem rankFineRestrictionSpan (P : I → G) (η : G → G → F) (ω : G → F)
    (hs : ∀ x y, η x y = η y x)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (ω (P i)))
      (fun z : PairIndex I => algebraMap F L (η (P z.val.1) (P z.val.2)))))
    (e : Option J ≃ I) (b : I → W) (B : LinearMap.BilinForm F W) (f : W →ₗ[F] F)
    (hb : ∀ i j, B (b i) (b j) = η (P i) (P j)) (hf : ∀ i, f (b i) = ω (P i)) :
    let v := fun i => b (e (some i)) - (f (b (e (some i))) / f (b (e none))) • b (e none)
    let M := Matrix.of fun i j => algebraMap F L (B (v i) (v j))
    let D := IntermediateField.adjoin K (Set.range fun i => algebraMap F L (ω (P i)))
    f (b (e none)) ≠ 0 ∧ LinearIndependent F v ∧
    Submodule.span F (Set.range v) = Submodule.span F (Set.range b) ⊓ LinearMap.ker f ∧
    (∃ d : Module.Basis J F ↥(Submodule.span F (Set.range b) ⊓ LinearMap.ker f : Submodule F W),
      ∀ i, (d i).val = v i) ∧
    AlgebraicIndependent D (fun z : PairIndex J => M z.val.1 z.val.2) ∧
    Transcendental D M.det := by
  intro v M D
  obtain ⟨hn,hk,ha,ht⟩ := rankFineRestrictionBasis P η ω hs hi e b B f hb hf
  have hdet : M.det ≠ 0 := by
    intro hz
    apply ht
    change IsAlgebraic D M.det
    rw [hz]
    exact (show IsIntegral D (0 : L) from isIntegral_zero).isAlgebraic
  let N := Matrix.of fun i j => B (v i) (v j)
  have hN : N.det ≠ 0 := by
    intro he
    apply hdet
    change ((algebraMap F L).mapMatrix N).det = 0
    rw [← RingHom.map_det,he,map_zero]
  let row : W →ₗ[F] (J → F) := LinearMap.pi fun j => B.flip (v j)
  have hli : LinearIndependent F v :=
    LinearIndependent.of_comp row (Matrix.linearIndependent_rows_of_det_ne_zero hN)
  have span : Submodule.span F (Set.range v) =
      Submodule.span F (Set.range b) ⊓ LinearMap.ker f := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨i,rfl⟩
      exact ⟨Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self _))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))),hk i⟩
    · let π : W →ₗ[F] W := LinearMap.id - ((f (b (e none)))⁻¹ • f).smulRight (b (e none))
      have proj (x : W) : π x = x - (f x / f (b (e none))) • b (e none) := by
        simp only [π,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
          LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
      have hπ : Submodule.span F (Set.range b) ≤
          (Submodule.span F (Set.range v)).comap π := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        obtain ⟨j,rfl⟩ := e.surjective i
        change π (b (e j)) ∈ Submodule.span F (Set.range v)
        rw [proj]
        cases j with
        | none => simp [div_self hn]
        | some j => exact Submodule.subset_span (show v j ∈ Set.range v from ⟨j,rfl⟩)
      intro x hx
      have hx' : π x ∈ Submodule.span F (Set.range v) := hπ hx.1
      simpa only [proj,LinearMap.mem_ker.mp hx.2,zero_div,zero_smul,sub_zero] using hx'
  refine ⟨hn,hli,span,⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ span),?_⟩,ha,ht⟩
  intro i
  rw [Module.Basis.map_apply]
  change ((Module.Basis.span hli) i).val = v i
  simp

#print axioms rankFineRestrictionSpan
end Q484.Height



