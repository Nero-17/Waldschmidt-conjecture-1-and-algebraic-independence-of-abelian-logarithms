import JOrdinaryAppSigma
import JOrdinaryAppInsert
import Q484.Spectral.N6CanonicalFlux

namespace Q484.Spectral
open Q484.ExtensionsFull Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real
open scoped Classical

noncomputable def ordinaryLogCost (T : ImageTarget) {S : Type} [Fintype S]
    (x : S → T.Y) (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    WithBot ℝ := if V = 0 then ⊥ else ↑(T.cost S x D V)

theorem completeLogInsertion (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    {S I : Type} [Fintype S] [Fintype I] (x : S → T.Y) (e : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    ordinaryLogCost T x (incidenceBasis e D) (incidenceTensor e D V) =
      ordinaryLogCost T (x ∘ e) D V := by
  have he : incidenceTensor e D V = 0 ↔ V = 0 := by
    constructor
    · intro h
      funext v
      exact congrFun h (incidenceEquiv e D v)
    · intro h
      subst V
      rfl
  unfold ordinaryLogCost
  obtain ⟨_,_,n,_⟩ := ht.2
  haveI : Nonempty T.Y := n
  simp only [he, ordinaryInsertion T ht.1 x e D V]

theorem completeOrdinarySpectrum (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    {S : Type} [Fintype S] (x : S → T.Y) (pos : ∃ i j, 0 < T.dist (x i) (x j)) :
    ∃ (Q : OrdinarySystem S) (t : ℝ), 0 < t ∧
      (∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        ordinaryLogCost T x D V =
          if V = 0 then ⊥ else ↑(t * (log (Q.value D V) / log 2))) ∧
      (∀ (J : Type) [Fintype J] (d : J → S → Type) [∀ j i, Fintype (d j i)]
        (V : ∀ j, (∀ i, d j i) → ℂ),
        Q.value (fun i => Σ j, d j i) (sigmaDirectTensor d V) = ∑ j, Q.value (d j) (V j)) ∧
      (∀ (D : S → Type) [∀ i, Fintype (D i)], Q.value D 0 = 0) := by
  haveI : Nontrivial S := by
    obtain ⟨i,j,hij⟩ := pos
    refine ⟨i,j,?_⟩
    rintro rfl
    rw [ht.1.self] at hij
    exact lt_irrefl _ hij
  obtain ⟨Q,t,ht',hv⟩ := (n6OfOrdinary ht.1).full.positive S x pos
  refine ⟨Q,t,ht',?_,?_,fun D _ => Q.zero D⟩
  · intro D _ V
    by_cases h : V = 0
    · simp [ordinaryLogCost,h]
    · simp [ordinaryLogCost,h,hv D V h]
  · intro J _ d _ V
    exact OrdinarySystem.sigmaAdd d V Q

#print axioms completeOrdinarySpectrum
#print axioms completeLogInsertion
end Q484.Spectral
