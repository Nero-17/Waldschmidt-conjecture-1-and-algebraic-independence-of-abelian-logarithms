import Q484.Unnumbered.SixCondition
import Q484.Unnumbered.SixChar
import Q484.Unnumbered.SixLift
import Q484.Unnumbered.SixSym
import Q484.Unnumbered.SixSpanReduction

namespace Q484.Tensor
open Q484.Unnumbered Q484.Stopping

theorem six_outside {N : ℕ} [NeZero N] (S T : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (h : Matrix (Fin 3) (Fin 3) ℂ) (hs : h.transpose = h) (hc : sepConditioned S h)
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ T).index) :
    ¬ ∀ i j : Fin 3, (fun k : Fin 3 × Fin 3 =>
      (symmetricEntry i j k.1 k.2 : ZMod N)) ∈ T := by
  intro ht
  obtain ⟨c,hn,hz⟩ := six_char _ (sep_comap_proper S T g hi)
  obtain ⟨a,ha,he⟩ := six_lift c hn (fun i j =>
    hz _ (show _ ∈ S ⊔ T.comap g.toAddMonoidHom from
      (le_sup_right : T.comap g.toAddMonoidHom ≤ S ⊔ T.comap g.toAddMonoidHom)
        (show _ ∈ T.comap g.toAddMonoidHom from sixSym_mem g M hg T ht i j)))
  exact hn (sep_no_skew S h hs hc c (fun x hx => hz x
    ((le_sup_left : S ≤ S ⊔ T.comap g.toAddMonoidHom) hx)) a ha he)

theorem six_outside_span {κ : Type} [Fintype κ] [DecidableEq κ] {N n : ℕ} [NeZero N]
    (e : Option κ ≃ Fin 3 × Fin 3) (he : e none = (0,0))
    (a : Fin n → Option κ → ℤ) (S T : AddSubgroup (Fin 3 × Fin 3 → ZMod N))
    (hT : ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T)
    (h : Matrix (Fin 3) (Fin 3) ℂ) (hs : h.transpose = h) (hc : sepConditioned S h)
    (g : (Fin 3 × Fin 3 → ZMod N) ≃+ (Fin 3 × Fin 3 → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ T).index) :
    integralForm ℂ (Pi.single (none : Option κ) 1) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) ∨
      ∃ t, integralForm ℂ (sampleFive e t) ∉
      Submodule.span ℂ (Set.range fun i => integralForm ℂ (a i)) :=
  sepSixOutside e he a T hT (six_outside S T h hs hc g M hg hi)

#print axioms six_outside_span
end Q484.Tensor
