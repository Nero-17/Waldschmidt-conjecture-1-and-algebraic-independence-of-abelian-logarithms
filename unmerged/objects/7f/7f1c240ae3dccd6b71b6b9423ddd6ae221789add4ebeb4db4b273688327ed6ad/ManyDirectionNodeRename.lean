import Q484.JointCrystal.ManyDirectionNodeCompose
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial Matrix
variable {I K V : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]
    {d D : ℕ} (h : Fin d ≃ Letter I) (r : ℕ)
    (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a y : ManyNode I D)
    (lift : I × Fin 5 → V)

theorem manyDirectionNodeRename (x : V → K)
    (hx : ∀ j, x (lift j) = algebraMap ℚ K (manyNaturalPoint y j)) (ψ : K →+* ℂ) :
    (fun i => ψ (eval x (rename lift (manyDirectionNodeCompose h r p a K i)))) =
      fun i => polyH (2*r) (tensorPower (2*r)) (manyJetBlock (manyNodeMatrix ℂ y))
        (manyJetBlock (manyNodeMatrix ℂ a)) (manyDirection I ℂ)
        (manyGridValue p y) (manyGridValue p a) (h ∘ i) := by
  rw [← manyDirectionNodeCompose_eval h r p a y ψ]
  funext i
  rw [eval_rename, show x ∘ lift = fun j => algebraMap ℚ K (manyNaturalPoint y j) from funext hx]

theorem manyDirectionNodeRename_true {E : Type} [Field E] (τ : K →+* E) (z : V → E)
    (hz : eval₂Hom (τ.comp (algebraMap ℚ K)) (z ∘ lift) (manyVariableEquation p) = 0)
    (i : Fin (2*r) → Fin d) :
    eval z (MvPolynomial.map τ (rename lift (manyDirectionNodeCompose h r p a K i))) =
      τ (pureCoordinates (2*r) (manyDirection I K ∘ h) i) := by
  have hz' : eval z (MvPolynomial.map τ (rename lift
      (MvPolynomial.map (algebraMap ℚ K) (manyVariableEquation p)))) = 0 := by
    rw [← hz]
    generalize manyVariableEquation p = q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q u hq hu => simp only [map_add,hq,hu]
    | mul_X q j hq => simp only [map_mul,hq,map_X,rename_X,eval_X,eval₂Hom_X',Function.comp_apply]
  simp only [manyDirectionNodeCompose,manyDirectionPolynomial,manyWordPolynomial,
    map_sub,rename_C,rename_X,map_mul,map_prod,aeval_X,aeval_C,Function.id_def,
    manyNodeDirectionMap,Option.elim_none,map_C,eval_C,hz',zero_mul,sub_zero]
  change eval z (MvPolynomial.map τ (rename lift
    (C (pureCoordinates (2*r) (manyDirection I K) (h ∘ i)) : MvPolynomial (I × Fin 5) K))) = _
  simp only [rename_C,map_C,eval_C,pureCoordinates,Function.comp_apply]

#print axioms manyDirectionNodeRename
#print axioms manyDirectionNodeRename_true
end Q484.JointCrystal



