import Q484.JointCrystal.ManyDirectionNodeImage
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]
    {d D : ℕ} (h : Fin d ≃ Letter I) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a y : ManyNode I D)

def manyDirectionNodeCompose (K : Type) [Field K] [CharZero K] (i : Fin (2*r) → Fin d) :
    MvPolynomial (I × Fin 5) K :=
  aeval (fun j => MvPolynomial.map (algebraMap ℚ K) (manyNodeDirectionMap p a j))
    (manyDirectionPolynomial h id r K i)

theorem manyDirectionNodeCompose_eval (ψ : K →+* ℂ) :
    (fun i => ψ (eval (fun t => algebraMap ℚ K (manyNaturalPoint y t))
      (manyDirectionNodeCompose h r p a K i))) =
      fun i => polyH (2*r) (tensorPower (2*r)) (manyJetBlock (manyNodeMatrix ℂ y))
        (manyJetBlock (manyNodeMatrix ℂ a)) (manyDirection I ℂ)
        (manyGridValue p y) (manyGridValue p a) (h ∘ i) := by
  let x := fun j => algebraMap ℚ K (manyDirectionPoint p a y j)
  let z := fun t => algebraMap ℚ K (manyNaturalPoint y t)
  have hmap (q : MvPolynomial (I × Fin 5) ℚ) :
      eval z (MvPolynomial.map (algebraMap ℚ K) q) =
        algebraMap ℚ K (eval (manyNaturalPoint y) q) := by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q q' hq hq' => simp only [map_add,hq,hq']
    | mul_X q i hq => simp only [map_mul,hq,map_X,eval_X,z]
  have he : (aeval z : MvPolynomial (I × Fin 5) K →ₐ[K] K).comp
      (aeval (fun j => MvPolynomial.map (algebraMap ℚ K) (manyNodeDirectionMap p a j))) =
      aeval x := by
    ext j
    simp only [AlgHom.comp_apply,aeval_X,aeval_eq_eval,eval_X,hmap,manyNodeDirectionMap_eval,x]
  rw [← manyPhysicalDirection_eq h id r p a y x (fun _ => rfl) ψ]
  funext i
  apply congrArg ψ
  simpa only [AlgHom.comp_apply,aeval_eq_eval,manyDirectionNodeCompose,z] using
    DFunLike.congr_fun he (manyDirectionPolynomial h id r K i)

#print axioms manyDirectionNodeCompose_eval
end
end Q484.JointCrystal
