import Q484.Crystal.ExceptionNeroGateShiftGround
import Q484.Crystal.ExceptionNeroEvenProducts

namespace Q484.Crystal
variable {L I : Type} [Field L] [Algebra L ℂ] [Fintype I]

private theorem neroWordExtend (n : ℕ) (f : NeroSL L → L)
    (hf : f ∈ exceptionFourWords (neroDropLinear L) {1} n) :
    ∃ F ∈ exceptionFourWords (neroDropLinear ℂ) {1} n,
      ∀ x : NeroSL L, F (neroGateCast x) = algebraMap L ℂ (f x) := by
  induction n generalizing f with
  | zero =>
    change f ∈ ({1} : Set (NeroSL L → L)) at hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact ⟨1,Set.mem_singleton _,fun _ => (map_one _).symm⟩
  | succ n ih =>
    obtain ⟨_,⟨v,j,rfl⟩,w,hw,rfl⟩ := hf
    obtain ⟨W,hW,eW⟩ := ih w hw
    refine ⟨_,⟨_,⟨fun k => algebraMap L ℂ (v k),j,rfl⟩,W,hW,rfl⟩,?_⟩
    intro x
    simp only [Pi.mul_apply,eW,map_mul]
    simp [neroGateCast, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem neroSpanExtend {α β : Type} (ι : α → β)
    (S : Set (α → L)) (T : Submodule ℂ (β → ℂ))
    (gen : ∀ f ∈ S, ∃ F ∈ T, ∀ x, F (ι x) = algebraMap L ℂ (f x))
    (f : α → L) (hf : f ∈ Submodule.span L S) :
    ∃ F ∈ T, ∀ x, F (ι x) = algebraMap L ℂ (f x) := by
  induction hf using Submodule.span_induction with
  | mem f h => exact gen f h
  | zero => exact ⟨0,T.zero_mem,fun x => (map_zero _).symm⟩
  | add f g _ _ ha hb =>
    obtain ⟨F,hF,eF⟩ := ha
    obtain ⟨G,hG,eG⟩ := hb
    exact ⟨F + G,T.add_mem hF hG,fun x => by simp only [Pi.add_apply,eF,eG,map_add]⟩
  | smul c f _ ha =>
    obtain ⟨F,hF,eF⟩ := ha
    exact ⟨algebraMap L ℂ c • F,T.smul_mem _ hF,
      fun x => by simp only [Pi.smul_apply,smul_eq_mul,eF,map_mul]⟩

theorem exceptionNeroEvenExtend (M : I → ℕ) (G : (I → NeroSL L) → L)
    (hG : G ∈ neroEvenProducts L M) :
    ∃ F ∈ neroEvenProducts ℂ M, ∀ x : I → NeroSL L,
      F (fun i => neroGateCast (x i)) = algebraMap L ℂ (G x) := by
  unfold neroEvenProducts at hG
  refine neroSpanExtend (fun (x : I → NeroSL L) i => neroGateCast (x i)) _ (neroEvenProducts ℂ M) ?_ G hG
  rintro _ ⟨n,P,hP,rfl⟩
  have each (i : I) : ∃ Q ∈ Submodule.span ℂ (exceptionFourWords (neroDropLinear ℂ) {1} (n i)),
      ∀ x : NeroSL L, Q (neroGateCast x) = algebraMap L ℂ (P i x) := by
    refine neroSpanExtend neroGateCast _ _ ?_ (P i) (hP i).2.2
    intro f hf
    obtain ⟨F,hF,eF⟩ := neroWordExtend (n i) f hf
    exact ⟨F,Submodule.subset_span hF,eF⟩
  choose Q hQ eQ using each
  refine ⟨fun g => ∏ i, Q i (g i),Submodule.subset_span
    ⟨n,Q,fun i => ⟨(hP i).1,(hP i).2.1,hQ i⟩,rfl⟩,?_⟩
  intro x
  simp only [map_prod,eQ]

#print axioms exceptionNeroEvenExtend
end Q484.Crystal

