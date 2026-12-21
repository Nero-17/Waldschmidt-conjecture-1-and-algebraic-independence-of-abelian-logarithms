import JActualAppNextTargets
import Q484.Spectral.PlacedPositive
namespace Q484.Spectral
open scoped Classical

theorem ordinaryInsertion (T : ImageTarget) (hn : T.ordinary) [Nonempty T.Y]
    {S I : Type} [Fintype S] [Fintype I] (x : S → T.Y) (e : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    T.cost S x (incidenceBasis e D) (incidenceTensor e D V) = T.cost I (x ∘ e) D V := by
  by_cases hv : V = 0
  · subst V
    change T.cost S x (incidenceBasis e D) 0 = _
    rw [hn.zero, hn.zero]
  have hw : incidenceTensor e D V ≠ 0 := by
    intro he
    apply hv
    funext y
    simpa [incidenceTensor] using congrFun he (incidenceEquiv e D y)
  rcases subsingleton_or_nontrivial S with hs | hs
  · have h : Nonempty T.Y := inferInstance
    obtain ⟨y⟩ := h
    rcases isEmpty_or_nonempty S with hem | hne
    · have hx : x = fun _ => y := by funext i; exact (hem.false i).elim
      rw [hx]
      exact (hn.collapse _ y _ _ hw).trans (hn.collapse _ y _ _ hv).symm
    · obtain ⟨s⟩ := hne
      have hx : x = fun _ => x s := by funext i; exact congrArg x (hs.elim i s)
      rw [hx]
      exact (hn.collapse _ (x s) _ _ hw).trans (hn.collapse _ (x s) _ _ hv).symm
  · obtain ⟨Q,t,_,hvalue,hplaced⟩ := hn.normal S x
    exact (hvalue _ _ hw).trans (hplaced I e D V hv).symm

open Q484.ExtensionsFull Q484.Unnumbered20 Q484.Tensor Q484.Perimeter

theorem completeOrdinaryInsertion (T : ImageTarget) (ht : T ∈ completeOrdinaryTargetsN6)
    {S I : Type} [Fintype S] [Fintype I] (x : S → T.Y) (e : I → S)
    (D : I → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) :
    T.cost S x (incidenceBasis e D) (incidenceTensor e D V) = T.cost I (x ∘ e) D V := by
  obtain ⟨m,c,n,metric,geo⟩ := ht.2
  letI : Nonempty T.Y := n
  exact ordinaryInsertion T ht.1 x e D V

#print axioms completeOrdinaryInsertion
end Q484.Spectral
