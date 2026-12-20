import Q484.Crystal.ExceptionNeroGateLower
import Q484.Crystal.ExceptionNeroGateModeShift
import Q484.Crystal.ExceptionNeroGateOrderSize
import Q484.Crystal.ExceptionNeroGateGround
import Q484.Crystal.ExceptionNeroEvenExtend

namespace Q484.Crystal
open scoped Classical
variable {L I H Ω : Type} [Field L] [Algebra L ℂ] [Fintype I] [DecidableEq I] [Fintype Ω]
set_option maxHeartbeats 1800000

def neroGateFamily (d : I → ℕ) (p q : Fin 4 → L × L) (G : H → I → NeroSL L)
    (F₀ : (I → NeroSL L) → L) : Set (H → L) :=
  {f | ∃ (h r e b : I → ℕ), (∀ i, (e i=0 ∨ e i=2) ∧ 4*h i+4*r i+e i+2*b i=4*d i) ∧
    ∃ (tail : I → Fin 4) (σ : (Σ a : NeroJointParts h r ⊕ NeroJointPairs b,
      Fin (neroPadSize (neroJointSizes h r e) a)) ≃ Fin (∑ i, 4*d i)),
    let test := neroModeTest (m:=neroPadSize (neroJointSizes h r e)) σ p q
      (neroPadTag (m:=neroJointSizes h r e) (fun a => neroActiveTag (e a.1) (tail a.1) a.2)
        (fun _ => 0)) (Sum.elim Sigma.fst Sigma.fst) (fun j i => (G j i).val)
    ∃ v, (∀ a, test a v ∈ Submodule.span L (Set.range fun z : ↥(neroGateSpan
      (fun i => 3*d i) F₀) => fun j => z.val (G j))) ∧ ∃ a, f = test a v}

theorem exceptionNeroGateFamily [Fintype H] (w : ℂ) (hw : w^2 = -3)
    (ℓ : Ω → I → (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (c : Ω → ℂ)
    (d : I → ℕ) (t k : Ω → I → ℕ)
    (ht : ∀ ω i, t ω i ≤ d i) (et : ∀ ω i, Even (t ω i)) (hk : ∀ ω i, k ω i ≤ t ω i)
    (p q : Fin 4 → L × L)
    (hp : neroModeCast p = neroConcreteNormalize (neroConcreteP w))
    (hq : neroModeCast q = neroConcreteNormalize (neroConcreteQ w))
    (G : H → I → NeroSL L) (F₀ : (I → NeroSL L) → L)
    (hc : ∀ x, neroPolarFunction t k ℓ c (fun i => neroGateCast (x i)) = algebraMap L ℂ (F₀ x))
    (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (hf : ∀ x, neroPolarFunction t k ℓ c x = MvPolynomial.eval (neroCoordinates x) Q)
    (P : (I → NeroSL L) → L) (hP : P ∈ neroEvenProducts L (fun i => 3*d i)) :
    (fun j => F₀ (G j) * P (G j)) ∈ Submodule.span L (neroGateFamily d p q G F₀) := by
  let V := neroGateFamily d p q G F₀
  let g := fun j i => neroGateCast (G j i)
  obtain ⟨P',hp',hres⟩ := exceptionNeroEvenExtend _ P hP
  have ee : Set.range (fun z : ↥V => z.val) = neroGateFamily d p q G F₀ := by
    ext y
    exact ⟨by rintro ⟨z,rfl⟩; exact z.property,fun hy => ⟨⟨y,hy⟩,rfl⟩⟩
  rw [← ee]
  refine exceptionNeroGateLower w hw ℓ c d t k ht et hk g (fun z : ↥V => z.val) ?_ P' hp' _ ?_
  · intro R U hr Z hZ A
    have hs := exceptionNeroGateGround (fun i => 3*d i) G _ F₀ hc Q hf
    obtain ⟨h,r,e,b,count,tail,all⟩ := exceptionNeroGateModeShift w hw ℓ c d t k ht et hk
      R U hr p q hp hq (fun j i => (G j i).val) g (fun _ _ _ _ => rfl)
      (fun z : ↥(neroGateSpan (fun i => 3*d i) F₀) => fun j => z.val (G j)) hs Z hZ
    obtain ⟨σ,_⟩ := exceptionNeroGateOrderSize d h r e b count
    refine Submodule.span_mono ?_ (all (fun _ => 0) _ σ A)
    rintro _ ⟨v,hv,a,rfl⟩
    exact ⟨⟨_,h,r,e,b,count,tail,σ,v,hv,a,rfl⟩,rfl⟩
  · intro j
    simp only [map_mul, g, hc, hres]
#print axioms exceptionNeroGateFamily
end Q484.Crystal
