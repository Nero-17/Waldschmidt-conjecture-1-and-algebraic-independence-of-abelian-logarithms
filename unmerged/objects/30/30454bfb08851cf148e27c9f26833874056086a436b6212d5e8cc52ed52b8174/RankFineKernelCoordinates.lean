import Q484.HeightFull.RankPencil

namespace Q484.Height

theorem rankFineKernelCoordinates {I K L F : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Field K] [Field L] [Field F] [Algebra K L] [Algebra F L]
    (B : LinearMap.BilinForm F (I → F)) (f : (I → F) →ₗ[F] F)
    (h : Sym2 I → F)
    (entries : ∀ i j, B (Pi.single i 1) (Pi.single j 1) = h s(i,j))
    (hi : AlgebraicIndependent K (Sum.elim (fun i : I => algebraMap F L (f (Pi.single i 1)))
      (fun z => algebraMap F L (h z)))) :
    B.Nondegenerate ∧ (B.restrict (LinearMap.ker f)).Nondegenerate ∧
      ∀ i : I, f (Pi.single i 1) ≠ 0 := by
  let e := Pi.basisFun F I
  have he (i : I) : e i = Pi.single i 1 := Pi.basisFun_apply _ _ _
  have hb (i j : I) : B (e i) (e j) = h s(i,j) := by rw [he, he, entries]
  obtain ⟨_, _, ht, hd⟩ := sw_pencil_of_joint (K := K) (L := L) e B f h hb
    (by simpa only [he] using hi)
  have hn : B.Nondegenerate := by
    by_contra hB
    have hz := (hd 0).mp (by simpa only [zero_smul, add_zero] using hB)
    apply ht
    rw [← hz, map_zero]
    exact (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  refine ⟨hn,kernel_of_exception B f ?_ hn _ ((hd _).mpr rfl),?_⟩
  · have eq : B = B.flip := by
      apply e.ext
      intro i
      apply e.ext
      intro j
      change B (e i) (e j) = B (e j) (e i)
      rw [hb,hb]
      exact congrArg h Sym2.eq_swap
    exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y
  · intro i hi0
    have htr : Transcendental K (algebraMap F L (f (Pi.single i 1))) :=
      hi.transcendental (.inl i)
    rw [hi0,map_zero] at htr
    exact htr (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic

#print axioms rankFineKernelCoordinates
end Q484.Height
