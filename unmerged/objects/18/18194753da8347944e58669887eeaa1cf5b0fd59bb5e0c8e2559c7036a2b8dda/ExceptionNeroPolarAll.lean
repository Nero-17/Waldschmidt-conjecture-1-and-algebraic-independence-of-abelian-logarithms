import Q484.Crystal.ExceptionNeroPolarSingle
import Q484.Crystal.ExceptionNeroPolarExtract
import Q484.Crystal.ExceptionNeroPolarEven
namespace Q484.Crystal
open Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1200000
theorem exceptionNeroPolarAll {I : Type} [Fintype I] [DecidableEq I]
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ) (F : (I → NeroSL ℂ) → ℂ)
    (hQ : ∀ g, F g = MvPolynomial.eval (neroCoordinates g) Q)
    (h : ∀ x y : I → NeroSL ℂ, (∀ i, (y i).val = (x i).val ∨ (y i).val = -(x i).val) →
      F x = F y) : F ∈ Submodule.span ℂ (neroPolarAtoms I) := by
  refine (Submodule.span_le.mpr ?_ : _ ≤ Submodule.span ℂ (neroPolarAtoms I))
    (exceptionNeroPolarEven Q F hQ h)
  intro f hf
  obtain ⟨n,a,b,even,rfl⟩ := hf
  let W := fun i => neroPolarSingles ℂ (n i)
  let z := fun i (g : NeroSL ℂ) => ∏ j, g.val (a i j) (b i j)
  have hz : ∀ i ∈ univ, z i ∈ Submodule.span ℂ (W i) := by
    intro i _
    exact exceptionNeroPolarSingle _ (by simp) (by simpa using even i) (a i) (b i)
  suffices gen : (fun g : I → NeroSL ℂ => ∏ i, z i (g i)) ∈
      Submodule.span ℂ {r | ∃ t : I → NeroSL ℂ → ℂ, (∀ i ∈ univ, t i ∈ W i) ∧
        r = (fun g : I → NeroSL ℂ => ∏ i, t i (g i))} by
    refine Submodule.span_mono ?_ gen
    rintro _ ⟨t,ht,rfl⟩
    have ht' : ∀ i, t i ∈ neroPolarSingles ℂ (n i) := fun i => ht i (mem_univ i)
    simp only [neroPolarSingles,Set.mem_setOf_eq] at ht'
    choose m k ℓ hm em hk eq using ht'
    exact ⟨ℓ,m,k,em,hk,by funext g; exact Finset.prod_congr rfl fun i _ => congrFun (eq i) _⟩
  exact by
    have prod (s : Finset I) (z : I → NeroSL ℂ → ℂ)
        (hz : ∀ i ∈ s, z i ∈ Submodule.span ℂ (W i)) :
        (fun g : I → NeroSL ℂ => ∏ i ∈ s, z i (g i)) ∈
          Submodule.span ℂ {r | ∃ t : I → NeroSL ℂ → ℂ, (∀ i ∈ s, t i ∈ W i) ∧
            r = (fun g : I → NeroSL ℂ => ∏ i ∈ s, t i (g i))} := by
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
          have aux (y : (I → NeroSL ℂ) → ℂ)
              (hy : y ∈ Submodule.span ℂ {r | ∃ t : I → NeroSL ℂ → ℂ,
                (∀ j ∈ s, t j ∈ W j) ∧ r = (fun g : I → NeroSL ℂ => ∏ j ∈ s, t j (g j))}) :
              (fun g : I → NeroSL ℂ => v (g i) * y g) ∈
                Submodule.span ℂ {r | ∃ t : I → NeroSL ℂ → ℂ, (∀ j ∈ insert i s, t j ∈ W j) ∧
                  r = (fun g : I → NeroSL ℂ => t i (g i) * ∏ j ∈ s, t j (g j))} := by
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
    exact prod univ z hz
#print axioms exceptionNeroPolarAll
end Q484.Crystal
