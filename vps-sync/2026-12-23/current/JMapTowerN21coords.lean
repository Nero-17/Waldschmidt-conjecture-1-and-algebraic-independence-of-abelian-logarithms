import Mathlib
namespace Q484.HeightFull

/-- The two coefficients of the regulator in the oriented basis, with
the determinant pencil characterized as in n7RawSamePencil. -/
theorem n21coords {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [DecidableEq I] (e : Module.Basis Bool K V)
    (B : Matrix I I K) (q : I → K) (R : V)
    (sw : ∀ c : K, e.repr R false - c * e.repr R true =
      (B + c • Matrix.vecMulVec q q).det)
    (pencil : ∀ s : Bool → K, (∀ c : K, s false - c * s true =
      (B + c • Matrix.vecMulVec q q).det) ↔
      s = fun i : Bool => if i then -dotProduct q (B.adjugate.mulVec q) else B.det) :
    (e.repr R false = B.det ∧ e.repr R true = -dotProduct q (B.adjugate.mulVec q)) ∧
    R = B.det • e false - dotProduct q (B.adjugate.mulVec q) • e true := by
  have h := (pencil (fun i => e.repr R i)).mp sw
  have hf : e.repr R false = B.det := by simpa using congrFun h false
  have ht : e.repr R true = -dotProduct q (B.adjugate.mulVec q) := by
    simpa using congrFun h true
  refine ⟨⟨hf,ht⟩,e.repr.injective ?_⟩
  ext i
  cases i <;> simp [hf,ht, Finsupp.single_apply]
end Q484.HeightFull
