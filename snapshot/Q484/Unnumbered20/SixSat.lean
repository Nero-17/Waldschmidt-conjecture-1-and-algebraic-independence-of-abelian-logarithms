import Q484.Unnumbered.SixOutside
import Q484.Unnumbered.SixVandermonde
import Q484.Unnumbered.SixDimension

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Stopping
local notation "Idx" => Fin 3 × Fin 3

variable {κ : Type} [Fintype κ] [DecidableEq κ] {N n m : ℕ} [NeZero N]

theorem sixSatImage (e : Option κ ≃ Idx) (a : Fin n → Option κ → ℤ)
    (E : Submodule ℤ (Option κ → ℤ)) (ha : ∀ i, a i ∈ E)
    (sat : ∀ (d : ℤ) (X : Option κ → ℤ), d ≠ 0 → d • X ∈ E → X ∈ E)
    (T : AddSubgroup (Idx → ZMod N))
    (image : ∀ y, y ∈ T ↔ ∃ X ∈ E, (fun i => (X (e.symm i) : ZMod N)) = y) :
    ∀ X, sepInSpan a X → (fun i => (X (e.symm i) : ZMod N)) ∈ T := by
  rintro X ⟨d, hd, hX⟩
  have sub : Submodule.span ℤ (Set.range a) ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ha i
  exact (image _).mpr ⟨X, sat d X hd (sub hX), rfl⟩

theorem sixSatDimension (e : Option κ ≃ Idx) (he : e none = (0,0))
    (a : Fin (n+1) → Option κ → ℤ)
    (lin : LinearIndependent ℂ (fun i => integralForm ℂ (a i)))
    (E : Submodule ℤ (Option κ → ℤ)) (ha : ∀ i, a i ∈ E)
    (sat : ∀ (d : ℤ) (X : Option κ → ℤ), d ≠ 0 → d • X ∈ E → X ∈ E)
    (S T : AddSubgroup (Idx → ZMod N)) [Fintype S]
    (image : ∀ y, y ∈ T ↔ ∃ X ∈ E, (fun i => (X (e.symm i) : ZMod N)) = y)
    (h : Matrix (Fin 3) (Fin 3) ℂ) (hs : h.transpose = h)
    (U : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ)
    (hU : U * sampleJets (latticePair S)
      (latticeNode (fun i : Idx => h i.1 i.2)) m = 1)
    (g : (Idx → ZMod N) ≃+ (Idx → ZMod N))
    (M : Matrix (Fin 3) (Fin 3) (ZMod N))
    (hg : ∀ x i j, g x (i,j) = ∑ k, ∑ l, M i k * M j l * x (k,l))
    (hi : 1 < (S.map g.toAddMonoidHom ⊔ T).index) : n ≤ 7 := by
  exact sepSixDimension e a lin (six_outside_span e he a S T
    (sixSatImage e a E ha sat T image) h hs
    (sepConditioned_of_sampleJets S h U hU) g M hg hi)

#print axioms sixSatDimension
end Q484.Unnumbered20
