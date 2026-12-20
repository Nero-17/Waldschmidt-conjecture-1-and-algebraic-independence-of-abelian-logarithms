import Q484.HeightFull.Coordinates

namespace Q484.Height

variable {I K L F W : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Field K] [Field L] [Field F] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]

/-- The full regulator pencil on any positive-rank basis, including rank one. -/
theorem sw_pencil_of_joint
    (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (f : W →ₗ[F] F) (h : Sym2 I → F)
    (entries : ∀ i j, B (e i) (e j) = h s(i,j))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (f (e i)))
      (fun z => algebraMap F L (h z)))) :
    let M := LinearMap.BilinForm.toMatrix e B
    let v := fun i => f (e i)
    let r := fun i : Bool => if i then -dotProduct v (M.adjugate.mulVec v) else M.det
    (∀ s : Bool → F, (∀ c : F, s false - c * s true =
      (M + c • Matrix.vecMulVec v v).det) ↔ s = r) ∧
    AlgebraicIndependent K (fun i => algebraMap F L (r i)) ∧
    Transcendental K (algebraMap F L (r false / r true)) ∧
    ∀ c : F, ¬ (B + c • f.smulRight f).Nondegenerate ↔ c = r false / r true := by
  intro M v r
  have sw : ∀ c : F, r false - c * r true = (M + c • Matrix.vecMulVec v v).det := by
    intro c
    simp [r, pencil_det, sub_eq_add_neg]
  refine ⟨?_, regulator_coordinates_and_parameter e B f h entries hi r sw⟩
  intro s
  constructor
  · intro hs
    have h0 : s false = r false := by simpa using (hs 0).trans (sw 0).symm
    have h1 := (hs 1).trans (sw 1).symm
    rw [h0, one_mul, one_mul] at h1
    funext i
    cases i
    · exact h0
    · exact sub_right_inj.mp h1
  · rintro rfl
    exact sw

end Q484.Height
