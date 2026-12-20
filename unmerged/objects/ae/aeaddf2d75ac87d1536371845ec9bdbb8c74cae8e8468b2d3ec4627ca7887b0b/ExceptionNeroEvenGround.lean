import Q484.Crystal.ExceptionNeroGateShiftGround
import Q484.Crystal.ExceptionNeroEvenProducts

namespace Q484.Crystal
open Finset
variable {L I : Type} [Field L] [Algebra L ℂ] [Fintype I]

private theorem neroGroundWord (n : ℕ) (f : NeroSL ℂ → ℂ)
    (hf : f ∈ exceptionFourWords (neroDropLinear ℂ) {1} n) :
    (fun g : NeroSL L => f (neroGateCast g)) ∈
      Submodule.span ℂ ((fun w : NeroSL L → L => fun g => algebraMap L ℂ (w g)) ''
        exceptionFourWords (neroDropLinear L) {1} n) := by
  induction n generalizing f with
  | zero =>
    change f ∈ ({1} : Set (NeroSL ℂ → ℂ)) at hf
    rw [Set.mem_singleton_iff] at hf
    subst f
    exact Submodule.subset_span ⟨1,Set.mem_singleton _,by funext g; exact map_one _⟩
  | succ n ih =>
    obtain ⟨_,⟨v,j,rfl⟩,w,hw,rfl⟩ := hf
    let S := Submodule.span ℂ ((fun t : NeroSL L → L => fun g => algebraMap L ℂ (t g)) ''
      exceptionFourWords (neroDropLinear L) {1} (n+1))
    have step (k : Fin 2) :
        (fun g : NeroSL L => algebraMap L ℂ (g.val j k) * w (neroGateCast g)) ∈ S := by
      let T : (NeroSL L → ℂ) →ₗ[ℂ] (NeroSL L → ℂ) :=
        { toFun := fun z g => algebraMap L ℂ (g.val j k) * z g
          map_add' := by intros; funext g; exact mul_add _ _ _
          map_smul' := by intros; funext g; exact mul_left_comm _ _ _ }
      suffices h : Submodule.span ℂ ((fun t : NeroSL L → L => fun g => algebraMap L ℂ (t g)) ''
          exceptionFourWords (neroDropLinear L) {1} n) ≤ S.comap T from h (ih w hw)
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      change T _ ∈ S
      apply Submodule.subset_span
      refine ⟨_,⟨_,⟨Pi.single k 1,j,rfl⟩,t,ht,rfl⟩,?_⟩
      funext g
      change algebraMap L ℂ (g.val.mulVec (Pi.single k 1) j * t g) =
        algebraMap L ℂ (g.val j k) * algebraMap L ℂ (t g)
      simp [Matrix.mulVec,dotProduct,Pi.single_apply]
    have h := S.add_mem (S.smul_mem (v 0) (step 0)) (S.smul_mem (v 1) (step 1))
    convert h using 1
    funext g
    simp [neroGateCast, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

theorem exceptionNeroEvenGround (M : I → ℕ) (F : (I → NeroSL ℂ) → ℂ)
    (hF : F ∈ neroEvenProducts ℂ M) :
    (fun g : I → NeroSL L => F (fun i => neroGateCast (g i))) ∈
      Submodule.span ℂ ((fun f : (I → NeroSL L) → L => fun g => algebraMap L ℂ (f g)) ''
        (neroEvenProducts L M : Set ((I → NeroSL L) → L))) := by
  classical
  let S := Submodule.span ℂ ((fun f : (I → NeroSL L) → L => fun g => algebraMap L ℂ (f g)) ''
    (neroEvenProducts L M : Set ((I → NeroSL L) → L)))
  induction hF using Submodule.span_induction with
  | zero => exact S.zero_mem
  | add _ _ _ _ ha hb => exact S.add_mem ha hb
  | smul a _ _ ha => exact S.smul_mem a ha
  | mem f hf =>
    obtain ⟨n,P,hP,rfl⟩ := hf
    let W (i : I) := (fun t : NeroSL L → L => fun g => algebraMap L ℂ (t g)) ''
      exceptionFourWords (neroDropLinear L) {1} (n i)
    have liftP (i : I) : (fun g : NeroSL L => P i (neroGateCast g)) ∈ Submodule.span ℂ (W i) := by
      have hi := (hP i).2.2
      generalize P i = z at hi ⊢
      induction hi using Submodule.span_induction with
      | mem _ hx => exact neroGroundWord _ _ hx
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | smul a _ _ ha => exact Submodule.smul_mem _ a ha
    have prod (s : Finset I) (z : I → NeroSL L → ℂ)
        (hz : ∀ i ∈ s, z i ∈ Submodule.span ℂ (W i)) :
        (fun g : I → NeroSL L => ∏ i ∈ s, z i (g i)) ∈
          Submodule.span ℂ {r | ∃ t : I → NeroSL L → ℂ, (∀ i ∈ s, t i ∈ W i) ∧
            r = (fun g : I → NeroSL L => ∏ i ∈ s, t i (g i))} := by
      induction s using Finset.induction_on with
      | empty => exact Submodule.subset_span ⟨z,by simp,rfl⟩
      | @insert i s hi ih =>
        have a := hz i (mem_insert_self _ _)
        have b := ih (fun j hj => hz j (mem_insert_of_mem hj))
        simp only [Finset.prod_insert hi]
        generalize z i = u at a ⊢
        induction a using Submodule.span_induction with
        | zero => simp only [Pi.zero_apply,zero_mul,mul_zero]; exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => simp only [Pi.add_apply,add_mul]; exact Submodule.add_mem _ ha hb
        | smul c _ _ ha => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]; exact Submodule.smul_mem _ c ha
        | mem v hv =>

          -- Extend a product on the smaller set by its new factor.
          have aux (y : (I → NeroSL L) → ℂ)
              (hy : y ∈ Submodule.span ℂ {r | ∃ t : I → NeroSL L → ℂ,
                (∀ j ∈ s, t j ∈ W j) ∧ r = (fun g : I → NeroSL L => ∏ j ∈ s, t j (g j))}) :
              (fun g : I → NeroSL L => v (g i) * y g) ∈
                Submodule.span ℂ {r | ∃ t : I → NeroSL L → ℂ, (∀ j ∈ insert i s, t j ∈ W j) ∧
                  r = (fun g : I → NeroSL L => t i (g i) * ∏ j ∈ s, t j (g j))} := by
            induction hy using Submodule.span_induction with
            | zero => simp only [Pi.zero_apply,zero_mul,mul_zero]; exact Submodule.zero_mem _
            | add _ _ _ _ ha hb => simp only [Pi.add_apply,mul_add]; exact Submodule.add_mem _ ha hb
            | smul c _ _ ha => simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm]; exact Submodule.smul_mem _ c ha
            | mem _ ht =>
              obtain ⟨t,ht,rfl⟩ := ht
              apply Submodule.subset_span
              refine ⟨Function.update t i v,?_,?_⟩
              · intro j hj
                rcases mem_insert.mp hj with rfl | hj
                · simpa using hv
                · rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
                  exact ht j hj
              · funext g
                rw [Function.update_self]
                congr 1
                exact Finset.prod_congr rfl fun j hj => by
                  rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
          exact aux _ b
    have h := prod univ (fun i g => P i (neroGateCast g)) (fun i _ => liftP i)
    suffices hs : Submodule.span ℂ {r | ∃ t : I → NeroSL L → ℂ, (∀ i ∈ univ, t i ∈ W i) ∧
        r = (fun g : I → NeroSL L => ∏ i, t i (g i))} ≤ S from hs h
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,rfl⟩
    choose u hu he using fun i => ht i (mem_univ i)
    apply Submodule.subset_span
    refine ⟨fun g => ∏ i, u i (g i), Submodule.subset_span
      ⟨n,u,fun i => ⟨(hP i).1,(hP i).2.1,Submodule.subset_span (hu i)⟩,rfl⟩,?_⟩
    funext g
    change algebraMap L ℂ (∏ i, u i (g i)) = ∏ i, t i (g i)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => congrFun (he i) (g i)

#print axioms exceptionNeroEvenGround
end Q484.Crystal


