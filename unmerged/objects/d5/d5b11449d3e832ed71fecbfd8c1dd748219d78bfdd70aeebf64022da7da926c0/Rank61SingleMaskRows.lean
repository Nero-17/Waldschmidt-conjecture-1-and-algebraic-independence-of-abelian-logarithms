import Q484.MixedFull.ProductJetEnvelope
import Q484.MixedFull.JetRowCosts

namespace Q484.Mixed
open Q484.Local Q484.Smooth NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical

variable {F I S E : Type} [Field F] [NumberField F]
    [AddCommGroup I] {d : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {q : ℕ} [Fact q.Prime] {place : Ideal (𝓞 Base)} [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    {J c : ℕ} {R cost recv arch : ℝ}
    {a : S → I → (Fin d → ℕ) → E → F}


theorem jetRowCosts.maskRows (data : jetRowCosts q place J a R c cost recv arch)
    (ok : I → Prop) [DecidablePred ok]
    (f : S → I → (Fin d → ℕ) → E → F)
    (h : ∀ i, ok i → ∀ u k z, a u i k z = f u i k z) :
    jetRowCosts q place J (fun u i k z => if ok i then f u i k z else 0) R c cost recv arch := by
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,hrow,
    reg,reg',rest⟩ := data
  refine ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,?_,?_,?_,rest⟩
  · intro i
    apply jointWithZero (hrow i)
    rintro z ⟨u,k,hk,m,rfl⟩
    by_cases hi : ok i
    · exact Or.inr ⟨u,k,hk,m,(h i hi u k m).trans (if_pos hi).symm⟩
    · exact Or.inl (if_neg hi)
  · intro l u i hi k hk z
    dsimp only
    split
    next hv => rw [← h i hv]; exact reg l u i hi k hk z
    next => rw [map_zero]; positivity
  · intro l u i hi k hk z
    dsimp only
    split
    next hv => rw [← h i hv]; exact reg' l u i hi k hk z
    next => rw [map_zero, norm_zero]; positivity

#print axioms jetRowCosts.maskRows
theorem physicalMaskedJetCosts [Fintype S] (ok : I → Prop) [DecidablePred ok] (fw : complexBallApproximation F) (hr : 0 ≤ R)
    (f : S → I → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => f u y k) R c cost recv arch) :
    let raw := fun u => productJet J (fun i k => if ok i then f u i k else 0)
    ∃ U : Matrix (JetIndex d J × I) (JetIndex d J × I) F,
      ((1 - U).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × I) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * U) j k = z) cost ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * U) j k)‖ ≤ (2:ℝ)^recv) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * U) j k)‖ ≤ (2:ℝ)^arch) :=
  physicalJetCosts q place fw hr (fun u i k => if ok i then f u i k else 0)
    (data.maskRows ok (fun u i k (_ : Unit) => f u i k) (fun _ _ _ _ _ => rfl))

#print axioms physicalMaskedJetCosts
end Q484.Mixed

