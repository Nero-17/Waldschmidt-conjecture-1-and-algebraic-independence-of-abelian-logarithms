import Q484.Crystal.ExceptionNeroDropDirections
import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
variable {K : Type} [Field K]

private theorem neroShiftWord (M : NeroSL K) (n : ℕ) (f : NeroSL K → K)
    (hf : f ∈ exceptionFourWords (neroDropLinear K) {1} n) :
    (fun g : NeroSL K => f ⟨g.val * M.val, by
      rw [Matrix.det_mul,g.property,M.property,one_mul]⟩) ∈
      exceptionFourWords (neroDropLinear K) {1} n := by
  induction n generalizing f with
  | zero =>
    change f ∈ ({1} : Set (NeroSL K → K)) at hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact Set.mem_singleton _
  | succ n ih =>
    obtain ⟨u,⟨v,j,rfl⟩,w,hw,rfl⟩ := hf
    refine ⟨_,⟨M.val.mulVec v,j,rfl⟩,_,ih w hw,?_⟩
    funext g
    change g.val.mulVec (M.val.mulVec v) j * _ = (g.val * M.val).mulVec v j * _
    rw [Matrix.mulVec_mulVec]

theorem exceptionNeroWordsShift (M : NeroSL K) (n : ℕ) (f : NeroSL K → K)
    (hf : f ∈ Submodule.span K (exceptionFourWords (neroDropLinear K) {1} n)) :
    (fun g : NeroSL K => f ⟨g.val * M.val, by
      rw [Matrix.det_mul,g.property,M.property,one_mul]⟩) ∈
      Submodule.span K (exceptionFourWords (neroDropLinear K) {1} n) := by
  induction hf using Submodule.span_induction with
  | mem u hu => exact Submodule.subset_span (neroShiftWord M n u hu)
  | zero => exact Submodule.zero_mem _
  | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
  | smul c u _ hu => exact Submodule.smul_mem _ c hu

#print axioms exceptionNeroWordsShift
end Q484.Crystal
