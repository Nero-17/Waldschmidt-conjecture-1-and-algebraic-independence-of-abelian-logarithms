import Q484.HeightFull.RankPencil
import Q484.HeightFull.RankPadicPair
import Q484.HeightFull.RankPairOrder

namespace Q484.Height
variable {I G K L F W : Type} [LinearOrder I] [Fintype I] [Nonempty I]
    [Field K] [Field L] [Field F] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]

theorem rankPencilBasis (e : Module.Basis I F W) (P : I → G)
    (η : G → G → F) (ω : G → F) (hs : ∀ x y, η x y = η y x)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (ω (P i)))
      (fun z : PairIndex I => algebraMap F L (η (P z.val.1) (P z.val.2))))) :
    ∃ B : LinearMap.BilinForm F W, ∃ f : W →ₗ[F] F,
    (∀ i j, B (e i) (e j) = η (P i) (P j)) ∧ (∀ i, f (e i) = ω (P i)) ∧
    let M := LinearMap.BilinForm.toMatrix e B
    let v := fun i => f (e i)
    let r := fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det
    (∀ s : Bool → F, (∀ c : F, s false - c * s true =
      (M + c • Matrix.vecMulVec v v).det) ↔ s = r) ∧
    AlgebraicIndependent K (fun i => algebraMap F L (r i)) ∧
    Transcendental K (algebraMap F L (r false / r true)) ∧
    ∀ c : F, ¬ (B + c • f.smulRight f).Nondegenerate ↔ c = r false / r true := by
  obtain ⟨B,f,h,he,hh,hf⟩ := rankPair e P η ω hs
  have hb (i j) := (he i j).trans (hh i j)
  have symm (i j) := (hb i j).trans ((hs _ _).trans (hb j i).symm)
  refine ⟨B,f,hb,hf,sw_pencil_of_joint e B f _ (rankPairEntries_mk e B symm)
    (rankPairOrder e B f ?_)⟩
  simpa only [hf,hb] using hi

#print axioms rankPencilBasis
end Q484.Height
