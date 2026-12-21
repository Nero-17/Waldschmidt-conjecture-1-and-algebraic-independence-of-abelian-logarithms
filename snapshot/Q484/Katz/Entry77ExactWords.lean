import Q484.Katz.Entry77RowCut
import Q484.Katz.Entry77LetterStream
namespace Q484.Katz
open Q484.Quant MvPolynomial

theorem entry77ExactWords {F K V X Ξ W T S : Type} [Field F] [NormedField K]
    [IsUltrametricDist K] {L : S → Type} [∀ v, NormedField (L v)]
    (σ : ∀ v, F →+* L v) (lift : ∀ v, L v →+* K)
    (iso : ∀ v a, ‖lift v a‖ = ‖a‖) (pt : ∀ v, V → L v)
    (raw : Ξ → Matrix X X F) (polyL : S → Ξ → Matrix X X (MvPolynomial V F))
    (s : Finset T) (c : S → Ξ → X → X → T → F)
    (words : S → Ξ → X → X → T → List W)
    (a : W → F) (P : W → MvPolynomial V F) (pureJet recvJet : W → K)
    (localM scale : ℝ) (unit : ∀ w, ‖pureJet w‖ ≤ 1)
    (bound : ∀ v z i j t, t ∈ s → ‖σ v (c v z i j t)‖ ≤ (2:ℝ)^localM)
    (ha : ∀ v w, lift v (σ v (a w)) = pureJet w)
    (hp : ∀ v w, lift v (eval (pt v) (MvPolynomial.map (σ v) (P w))) = recvJet w)
    (hr : ∀ v z i j, raw z i j = entry77Expand s (c v z i j) (words v z i j) a)
    (he : ∀ v z i j, polyL v z i j = entry77Expand s (C ∘ c v z i j) (words v z i j) P) :
    Entry77FiniteWords σ pt raw polyL localM scale (recvJet = pureJet) := by
  let φ := fun v => (lift v).comp (σ v)
  let ψ := fun v => (lift v).comp ((eval (pt v)).comp (MvPolynomial.map (σ v)))
  refine ⟨K,W,T,inferInstance,inferInstance,lift,s,(fun v z i j => φ v ∘ c v z i j),
    words,pureJet,recvJet,(fun _ => recvJet),0,iso,unit,?_,?_,le_rfl,?_,?_,zero_le_one,?_,id⟩
  · intro v z i j t ht
    simpa only [φ,Function.comp_apply,RingHom.comp_apply,iso] using bound v z i j t ht
  · intro v z i j
    rw [hr v]
    exact (entry77Expand_map (φ v) s (c v z i j) (words v z i j) a).trans
      (by rw [show φ v ∘ a = pureJet from funext (ha v)])
  · rw [mul_zero]
    positivity
  · intro v w
    simp
  · intro v z i j
    rw [he]
    have hc : ψ v ∘ C ∘ c v z i j = φ v ∘ c v z i j := by
      funext t
      simp [φ,ψ]
    exact (entry77Expand_map (ψ v) s (C ∘ c v z i j) (words v z i j) P).trans
      (by rw [hc,show ψ v ∘ P = recvJet from funext (hp v)])
#print axioms entry77ExactWords
end Q484.Katz

