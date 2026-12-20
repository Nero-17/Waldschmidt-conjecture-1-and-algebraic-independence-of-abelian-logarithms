import Q484.Crystal.ExceptionNeroDense
import Q484.Crystal.ShearDegree

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I : Type}

def neroNatShears (b : I × Fin 5 → ℕ) (i : I) : NeroSL ℂ :=
  ⟨fiveShears (fun j => (b (i,j) : ℂ)), fiveShears_det _⟩

theorem neroShearPullback (P : MvPolynomial (I × Fin 2 × Fin 2) ℂ) :
    ∃ Q : MvPolynomial (I × Fin 5) ℂ, ∀ z : I × Fin 5 → ℂ,
      eval z Q = eval (fun k : I × Fin 2 × Fin 2 =>
        fiveShears (fun j => z (k.1,j)) k.2.1 k.2.2) P := by
  choose p _ ep using fiveShears_degree ℂ
  let u : I × Fin 2 × Fin 2 → MvPolynomial (I × Fin 5) ℂ :=
    fun k => aeval (fun j => X (k.1,j)) (p k.2.1 k.2.2)
  refine ⟨aeval u P, fun z => ?_⟩
  have inner (i : I) :
      (aeval z : MvPolynomial (I × Fin 5) ℂ →ₐ[ℂ] ℂ).comp
        (aeval (fun j : Fin 5 => X (i,j))) = aeval (fun j => z (i,j)) := by
    ext j
    simp
  have outer : (aeval z : MvPolynomial (I × Fin 5) ℂ →ₐ[ℂ] ℂ).comp
      (aeval u) = aeval (fun k : I × Fin 2 × Fin 2 =>
        fiveShears (fun j => z (k.1,j)) k.2.1 k.2.2) := by
    ext k
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact (DFunLike.congr_fun (inner k.1) (p k.2.1 k.2.2)).trans
      (ep k.2.1 k.2.2 (fun j => z (k.1,j)))
  exact DFunLike.congr_fun outer P

theorem neroNatShearsDense (P : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (h : ∀ b : I × Fin 5 → ℕ, eval (neroCoordinates (neroNatShears b)) P = 0)
    (M : I → NeroSL ℂ) : eval (neroCoordinates M) P = 0 := by
  obtain ⟨Q, hQ⟩ := neroShearPullback P
  have hz : Q = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℕ => (n : ℂ)))
      (fun _ => by
        rw [← Set.image_univ]
        exact Set.infinite_univ.image (Nat.cast_injective (R := ℂ)).injOn)
    intro x hx
    choose b hb using fun k => hx k (Set.mem_univ k)
    have he : (fun k => (b k : ℂ)) = x := _root_.funext hb
    rw [← he, map_zero, hQ]
    exact h b
  choose z he using fun i => fiveShears_surj (M i).val (M i).property
  have hu := hQ (fun k => z k.1 k.2)
  rw [hz, map_zero] at hu
  unfold neroCoordinates
  simpa only [he] using hu.symm

theorem exceptionNeroShears [Fintype I] (n : I → ℕ) :
    LinearIndependent ℂ (fun a : ∀ i, NeroPeterIndex (n i) =>
      fun b : I × Fin 5 → ℕ => ∏ i, fourPeterEntry (neroNatShears b i).val
        (a i).1.val (a i).2.1.val (a i).2.2.val) :=
  exceptionNeroDense n neroNatShears neroNatShearsDense

#print axioms exceptionNeroShears
end
end Q484.Crystal

