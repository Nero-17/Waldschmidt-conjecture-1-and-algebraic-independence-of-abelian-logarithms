import Q484.HeightFull.LatticeBasis
import Q484.HeightFull.RankFineRestrictionSpan
open scoped Matrix
namespace Q484.Height
variable {I J G F K L W : Type} [LinearOrder I] [LinearOrder J] [Fintype J] [Nonempty J]
    [Field K] [Field F] [Field L] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]

theorem fineIntegralGram [CharZero L] (C : Matrix J J ℤ) (hc : C.det ≠ 0) (P : I → G) (η : G → G → F) (ω : G → F)
    (hs : ∀ x y, η x y = η y x)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (ω (P i)))
      (fun z : PairIndex I => algebraMap F L (η (P z.val.1) (P z.val.2)))))
    (e : Option J ≃ I) (b : I → W) (B : LinearMap.BilinForm F W) (f : W →ₗ[F] F)
    (hb : ∀ i j, B (b i) (b j) = η (P i) (P j)) (hf : ∀ i, f (b i) = ω (P i)) :
    let v := fun i => b (e (some i)) - (f (b (e (some i))) / f (b (e none))) • b (e none)
    let w := fun j => ∑ i, (C i j : F) • v i
    let D := IntermediateField.adjoin K (Set.range fun i => algebraMap F L (ω (P i)))
    Transcendental D (Matrix.of fun i j => algebraMap F L (B (w i) (w j))).det := by
  intro v w D
  obtain ⟨_,_,_,_,_,ht⟩ := rankFineRestrictionSpan P η ω hs hi e b B f hb hf
  let M := Matrix.of fun i j => algebraMap F L (B (v i) (v j))
  have he : (Matrix.of fun i j => algebraMap F L (B (w i) (w j))) =
      (C.map (Int.castRingHom L))ᵀ * M * C.map (Int.castRingHom L) := by
    ext i j
    simp only [w, M, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Int.coe_castRingHom, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_intCast,
      Finset.sum_mul, Finset.mul_sum]

    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [he]
  exact integer_gram_det_transcendental M ht C hc

#print axioms fineIntegralGram
end Q484.Height


