import JActualFifth1721
import Q484.Height.Pencil
namespace Q484.Native1421

theorem sixth21Root {F K T I : Type*} [Field F] [Field K] [Field T]
    [Algebra F T] [Algebra K T] [Fintype I] [DecidableEq I]
    (M : Matrix I I K) (v : I → K)
    (ht : Transcendental F (algebraMap K T
      (M.det / (-dotProduct v (M.adjugate.mulVec v))))) :
    (∃! c : K, (M + c • Matrix.vecMulVec v v).det = 0) ∧
      ∀ c : K, (M + c • Matrix.vecMulVec v v).det = 0 →
        Transcendental F (algebraMap K T c) := by
  refine fifth21RootTranscendental M v
    (fun b => if b then -dotProduct v (M.adjugate.mulVec v) else M.det) ht ?_
  intro c
  rw [Q484.Height.pencil_det]
  simp

end Q484.Native1421
