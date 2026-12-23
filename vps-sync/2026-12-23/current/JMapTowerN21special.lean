import Q484.Height.Fine
namespace Q484.Height

theorem n21_special {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q t : ι → L) (g h : Sym2 ι → L) (i j : Sym2 ι → ι) (b : K)
    (formula : ∀ z, h z = g z - t (i z) * q (j z) -
      algebraMap K L b * q (i z) * q (j z))
    (marked : AlgebraicIndependent K (Sum.elim (Sum.elim q t) g)) :
    let B := Matrix.of fun i j => h s(i,j)
    let slope := dotProduct q (B.adjugate.mulVec q)
    AlgebraicIndependent K (fun a : Bool => if a then slope else B.det) ∧
    (∀ c : L, (B + c • Matrix.vecMulVec q q).det = B.det + c * slope) ∧
    ∀ (a : ι) (u v : L) (c : L),
      (Matrix.diagonal (fun i => if i = a then u else 1) +
        c • Matrix.vecMulVec (fun i => if i = a then v else 0)
          (fun i => if i = a then v else 0)).det = u + c * v ^ 2 := by
  intro B slope
  exact ⟨regulator_independent K q h (fine_joint q t g h i j b formula marked),
    pencil_det B q, fun a u v c => by
      rw [pencil_det, (pencil_diag a u v).1, (pencil_diag a u v).2]⟩

#print axioms n21_special
end Q484.Height
