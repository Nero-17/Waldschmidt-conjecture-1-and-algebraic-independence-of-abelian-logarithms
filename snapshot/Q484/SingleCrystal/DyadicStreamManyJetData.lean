import Q484.SingleCrystal.DyadicStreamInactiveJet
import Q484.CompareFull.ExpandAlphabet
import Q484.MixedFull.ProductJet

namespace Q484.SingleCrystal
open Q484.CompareFull Q484.Mixed Q484.FourierCut MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000

theorem streamManyJetData {d J k m slots L H b : ℕ} {K V G σ β I : Type} [Field K]
    [DecidableEq β] [DecidableEq G]
    (idx : Fin slots ≃ Fin k × β × Fin d) (pick : I → Fin k → β × Fin d)
    (π : Equiv.Perm G) (poly : BoundedFrequency d m → G → (Fin d → ℕ) → MvPolynomial V K)
    (y : V → K) (ψ : K →+* ℂ) (Ω : Set (Fin d → ℝ)) (η : ℝ)
    (v : Fin d → Fin d → ℂ) (z : (Fin d → ℂ) → σ → ℂ)
    (keep : G → Prop) (x : G → Fin d → ℝ)
    (hone : retainedJets Ω η L H b J v (conjugatePolynomial ψ 1 z))
    (hactive : ∀ u, ∃ p : MvPolynomial σ K,
      retainedJets Ω η L H b J v (conjugatePolynomial ψ p z) ∧
      ∀ a, keep a → 3 * η ≤ Metric.infDist (x a) Ωᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        ψ (eval y (poly u (π a) i)) =
          holoMultiDeriv v i (conjugatePolynomial ψ p z) (fun j => (x a j : ℂ)) /
            ∏ j, ((i j).factorial : ℂ)) :
    let coeff := fun l : (I × RawDigit k) × (Fin k × β) =>
      Sum.elim (fun f => if l.2.2 = (pick l.1.1 l.2.1).1 then
        fun a i => eval y (poly (activeFrequency (m:=m) idx (pick l.1.1) f l.2) (π a) i)
        else fun (_ : G) i => if i = 0 then (1:K) else 0)
        (fun _ => fun (_ : G) i => if i = 0 then (1:K) else 0) l.1.2
    ∀ l, ∃ (p : MvPolynomial σ K) (c : G → (Fin d → ℕ) → K),
      productJet J (coeff l) = productJet J c ∧
      retainedJets Ω η L H b J v (conjugatePolynomial ψ p z) ∧
      ∀ a, keep a → 3 * η ≤ Metric.infDist (x a) Ωᶜ →
        ∀ i : Fin d → ℕ, (∑ j, i j) ≤ J →
        ψ (c a i) =
          holoMultiDeriv v i (conjugatePolynomial ψ p z) (fun j => (x a j : ℂ)) /
            ∏ j, ((i j).factorial : ℂ) := by
  intro coeff
  rintro ⟨⟨t,f|s⟩,r⟩
  · simp only [coeff, Sum.elim_inl]
    split
    · obtain ⟨p,hp,he⟩ := hactive (activeFrequency (m:=m) idx (pick t) f r)
      exact ⟨p,_,rfl,hp,he⟩
    · exact ⟨1,_,rfl,hone,fun a _ _ i _ => streamInactiveJet ψ v z i _⟩
  · exact ⟨1,coeff ((t,.inr s),r),rfl,hone,fun a _ _ i _ => streamInactiveJet ψ v z i _⟩

#print axioms streamManyJetData
end Q484.SingleCrystal
