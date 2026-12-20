import Q484.Unnumbered.SixCondition
import Q484.Stopping.LatticeSampling
import Q484.Stopping.Sampling

namespace Q484.Tensor
open Q484.Stopping

private theorem columns_eq_of_left_inverse {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (T : Matrix κ ι ℂ) (A : Matrix ι κ ℂ) (hT : T * A = 1)
    {a b : κ} (he : ∀ i, A i a = A i b) : a = b := by
  have h : (T * A) a a = (T * A) a b := by simp only [Matrix.mul_apply, he]
  by_contra hn
  simp [hT, Matrix.one_apply,hn] at h

theorem sepConditioned_of_sampleJets {N m : ℕ} [NeZero N]
    (S : AddSubgroup (Fin 3 × Fin 3 → ZMod N)) [Fintype S]
    (h : Matrix (Fin 3) (Fin 3) ℂ)
    (T : Matrix (Multiplicative (Fin 3 × Fin 3 → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hT : T * sampleJets (latticePair S)
      (latticeNode (fun i : Fin 3 × Fin 3 => h i.1 i.2)) m = 1) :
    sepConditioned S h := by
  intro a b ha hb hl he
  let f := fun c : Matrix (Fin 3) (Fin 3) ℕ =>
    Multiplicative.ofAdd (fun i : Fin 3 × Fin 3 => (c i.1 i.2 : ZMod N))
  have ev (c : Matrix (Fin 3) (Fin 3) ℕ) (hc : ∀ i j, c i j < N) :
      latticeNode (fun i : Fin 3 × Fin 3 => h i.1 i.2) (f c) =
        ∑ i, ∑ j, (c i j : ℂ) * h i j := by
    simp [latticeNode,integralForm_apply,latticeLift,f,Fintype.sum_prod_type,
      ZMod.val_natCast_of_lt,hc,-ZMod.val_natCast]
  have hp : latticePair S (f a) = latticePair S (f b) := by
    apply MonoidHom.ext
    intro x
    exact congrArg (fun z : ZMod N => Circle.toUnits (ZMod.toCircle z))
      (congrFun hl x.toAdd)
  have hf : f a = f b := by
    apply columns_eq_of_left_inverse T _ hT
    intro i
    simp only [sampleJets, Matrix.of_apply, hp, ev a ha,ev b hb,he]
  ext i j
  have hv := congrArg (fun z : Multiplicative (Fin 3 × Fin 3 → ZMod N) =>
    (z.toAdd (i,j)).val) hf
  simpa [f,ZMod.val_natCast_of_lt,ha,hb,-ZMod.val_natCast] using hv

end Q484.Tensor

