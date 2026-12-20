import Q484.Crystal.ExceptionNeroOrderedBlocks
import Q484.Crystal.ExceptionNeroOrderedDet

namespace Q484.Crystal
noncomputable section
variable {D P I Ω : Type} [Fintype D] [DecidableEq D] [Fintype P] [DecidableEq P]
    [Fintype Ω] {N : ℕ} {m : D → ℕ}

def neroPadSize (m : D → ℕ) : D ⊕ P → ℕ := Sum.elim m (fun _ => 2)

def neroPadRows (w : ℂ) (tag : P → Fin 4)
    (φ : ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ) :
    ∀ a : D ⊕ P, ((Fin (neroPadSize m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ
  | .inl a => φ a
  | .inr b => neroOrderedDet (neroConcreteNormalize (neroConcreteP w) (tag b))
      (neroConcreteNormalize (neroConcreteQ w) (tag b))

def neroPadInputs (v : ∀ a, Fin (m a) → Fin 2 → ℂ) :
    ∀ a : D ⊕ P, Fin (neroPadSize m a) → Fin 2 → ℂ
  | .inl a => v a
  | .inr _ => fun j => Pi.single j 1

theorem exceptionNeroOrderedPad (w : ℂ) (hw : w^2 = -3) (tag : P → Fin 4)
    (e : (Σ a : D ⊕ P, Fin (neroPadSize m a)) ≃ Fin N)
    (port : D ⊕ P → I) (v : ∀ a, Fin (m a) → Fin 2 → ℂ)
    (c : Ω → ℂ) (φ : Ω → ∀ a, ((Fin (m a) → Fin 2) → ℂ) →ₗ[ℂ] ℂ) :
    (fun g : I → NeroSL ℂ => ∑ ω, c ω * ∏ a, φ ω a (fun s =>
      ∏ k, (g (port (.inl a))).val.mulVec (v a k) (s k))) ∈
      LinearMap.range (neroOrderedRead (fun (_ : Unit) j => port (e.symm j).1)
        (fun _ => ∑ ω, c ω • neroBlockRow e (neroPadRows w tag (φ ω)))) := by
  let z := neroPadInputs (P:=P) v
  let u (j : Fin N) := z (e.symm j).1 (e.symm j).2
  have hu (b : Σ a : D ⊕ P, Fin (neroPadSize m a)) : u (e b) = z b.1 b.2 :=
    congrArg (fun t : Σ a : D ⊕ P, Fin (neroPadSize m a) => z t.1 t.2)
      (e.symm_apply_apply b)
  have h := exceptionNeroOrderedBlocks e (fun j => port (e.symm j).1)
    u c (fun ω => neroPadRows w tag (φ ω))
  simp only [hu,Equiv.symm_apply_apply,Fintype.prod_sum_type] at h
  convert h using 1
  funext g
  refine Finset.sum_congr rfl fun ω _ => ?_
  apply congrArg (fun y => c ω * y)
  symm
  refine Eq.trans ?_ (mul_one _)
  apply congrArg₂ (fun x y : ℂ => x * y)
  · rfl
  · exact Finset.prod_eq_one fun b _ =>
      exceptionNeroOrderedDetConcrete w hw (tag b) (g (port (.inr b)))

#print axioms exceptionNeroOrderedPad
end
end Q484.Crystal
