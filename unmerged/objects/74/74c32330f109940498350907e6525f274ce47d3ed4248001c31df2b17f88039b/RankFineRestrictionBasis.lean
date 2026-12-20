import Q484.HeightFull.RankFineRestriction

namespace Q484.Height
variable {I J G F K L W : Type} [LinearOrder I] [LinearOrder J] [Fintype J] [Nonempty J]
    [Field K] [Field F] [Field L] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]

theorem rankFineRestrictionBasis (P : I → G) (η : G → G → F) (ω : G → F)
    (hs : ∀ x y, η x y = η y x)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (ω (P i)))
      (fun z : PairIndex I => algebraMap F L (η (P z.val.1) (P z.val.2)))))
    (e : Option J ≃ I) (b : I → W) (B : LinearMap.BilinForm F W) (f : W →ₗ[F] F)
    (hb : ∀ i j, B (b i) (b j) = η (P i) (P j)) (hf : ∀ i, f (b i) = ω (P i)) :
    let v := fun i => b (e (some i)) - (f (b (e (some i))) / f (b (e none))) • b (e none)
    let M := Matrix.of fun i j => algebraMap F L (B (v i) (v j))
    let D := IntermediateField.adjoin K (Set.range fun i => algebraMap F L (ω (P i)))
    f (b (e none)) ≠ 0 ∧ (∀ i, v i ∈ LinearMap.ker f) ∧
    AlgebraicIndependent D (fun z : PairIndex J => M z.val.1 z.val.2) ∧
    Transcendental D M.det := by
  intro v M D
  obtain ⟨hn,hi',ht⟩ := rankFineRestriction P η ω hs hi e
  have nz : f (b (e none)) ≠ 0 := (hf (e none)).trans_ne hn
  refine ⟨nz,?_,?_⟩
  · intro i
    rw [LinearMap.mem_ker]
    simp only [v,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have entry (i j : J) : B (v i) (v j) =
      η (P (e (some i))) (P (e (some j))) -
      (ω (P (e (some i))) / ω (P (e none))) * η (P (e none)) (P (e (some j))) -
      (ω (P (e (some j))) / ω (P (e none))) * η (P (e (some i))) (P (e none)) +
      (ω (P (e (some i))) / ω (P (e none))) *
        (ω (P (e (some j))) / ω (P (e none))) * η (P (e none)) (P (e none)) := by
    simp only [v, map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,hf,hb]
    ring
  simp only [M,entry]
  exact ⟨hi',ht⟩

#print axioms rankFineRestrictionBasis
end Q484.Height
