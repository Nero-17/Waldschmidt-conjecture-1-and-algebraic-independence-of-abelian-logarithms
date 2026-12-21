import Q484.Spectral.SJFluxN7
namespace Q484.Spectral
open scoped Classical

def sjFullSiteN7 : Prop :=
  ∀ T ∈ sjFiniteTargetsN7, ∀ [Fintype T.Y],
    ∃ U ∈ n6CatTargets, ∃ e : T.Y ↪ U.Y,
      ∀ (D : T.Y → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
        V ≠ 0 → U.cost T.Y e D V = T.cost T.Y id D V

theorem sjFullExtensionN7 (src : sjFullSiteN7) :
    n6SpectralExtension sjFiniteTargetsN7 n6CatTargets := by
  intro T ht
  letI : Finite T.Y := ht.2
  letI : Fintype T.Y := Fintype.ofFinite _
  obtain ⟨U,hu,e,h⟩ := src T ht
  have t := n6CompleteData T ht.1
  have u := n6CompleteData U (n6CatSubset hu)
  have cost : ∀ (S : Type) [Fintype S] (q : S → T.Y) (D : S → Type)
      [∀ i, Fintype (D i)] (V : (∀ i,D i) → ℂ), V ≠ 0 →
      U.cost S (e ∘ q) D V = T.cost S q D V := by
    intro S _ q D _ V hv
    cases subsingleton_or_nontrivial T.Y with
    | inl hs =>
      obtain ⟨_,_,hn,_⟩ := ht.1.2
      have hc : q = fun _ => hn.some := funext fun _ => hs.elim _ _
      rw [hc]
      exact (u.collapse S (e hn.some) D V hv).trans (t.collapse S hn.some D V hv).symm
    | inr hn =>
      letI : Nontrivial T.Y := hn
      have hg : incidenceTensor q D V ≠ 0 := by
        intro he
        apply hv
        funext v
        simpa [incidenceTensor] using congrFun he (incidenceEquiv q D v)
      exact (u.group T.Y e S q D V hv).trans
        ((h _ _ hg).trans (t.group T.Y id S q D V hv).symm)
  refine ⟨U,hu,e,?_,cost⟩
  intro a b
  let x : Fin 2 → T.Y := ![a,b]
  have price := cost (Fin 2) x (fun i => i ∈ ({0,1} : Finset (Fin 2)) → ZMod 2)
    _ (fullDiagonal_ne_zero (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2))
  exact (u.wire (e ∘ x) 0 1 (by decide)).symm.trans
    (price.trans (t.wire x 0 1 (by decide)))

#print axioms sjFullExtensionN7
end Q484.Spectral
