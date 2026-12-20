import Q484.Crystal.ExceptionNeroGridPortDegree

namespace Q484.Crystal
open MvPolynomial

theorem exceptionNeroPortSpan {I R : Type} [Fintype I] [DecidableEq I] {N : ℕ}
    (d : ℕ) (nodes : I × Fin 5 → Fin (4*d+1) ↪ ℂ) (port : R → Fin N → I)
    (φ : R → ((Fin N → Fin 2) → ℂ) →ₗ[ℂ] ℂ)
    (bound : ∀ r i, (Finset.univ.filter (fun j => port r j = i)).card ≤ 4*d)
    (f : (I → NeroSL ℂ) → ℂ)
    (hf : f ∈ Submodule.span ℂ (Set.range (fun p : R × ((Fin N → Fin 2) → ℂ) =>
      fun g => φ p.1 (neroGridAction (port p.1) g p.2))))
    (hz : ∀ b : I × Fin 5 → Fin (4*d+1), f (neroGridShears (fun k => nodes k (b k))) = 0) :
    f = 0 := by
  have rep : ∃ p : MvPolynomial (I × Fin 5) ℂ,
      (∀ k, p.degreeOf k ≤ 4*d) ∧ ∀ z, eval z p = f (neroGridShears z) := by
    clear hz
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨r,v⟩,rfl⟩ := hx
      obtain ⟨p,hp,he⟩ := exceptionNeroGridPortDegree (port r) (φ r) v
      exact ⟨p,fun k => (hp k).trans (bound r k.1),he⟩
    | zero => exact ⟨0,by simp,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p,hp,ep⟩ := hx
      obtain ⟨q,hq,eq⟩ := hy
      exact ⟨p+q,fun k => (degreeOf_add_le _ _ _).trans (max_le (hp k) (hq k)),
        fun z => by rw [map_add,ep,eq,Pi.add_apply]⟩
    | smul c x _ hx =>
      obtain ⟨p,hp,ep⟩ := hx
      refine ⟨C c * p,fun k => (degreeOf_mul_le _ _ _).trans ?_,?_⟩
      · simpa only [degreeOf_C,zero_add] using hp k
      · intro z
        rw [map_mul,eval_C,ep,Pi.smul_apply,smul_eq_mul]
  obtain ⟨p,hp,he⟩ := rep
  have zero : p = 0 := by
    apply neroGridZero (fun _ => 4*d) nodes p hp
    intro b
    rw [he,hz]
  funext g
  choose z h using fun i => fiveShears_surj (g i).val (g i).property
  have hg : neroGridShears (fun k : I × Fin 5 => z k.1 k.2) = g := by
    funext i
    exact Subtype.ext (h i)
  have eq := he (fun k => z k.1 k.2)
  rw [hg,zero,map_zero] at eq
  exact eq.symm

#print axioms exceptionNeroPortSpan
end Q484.Crystal
