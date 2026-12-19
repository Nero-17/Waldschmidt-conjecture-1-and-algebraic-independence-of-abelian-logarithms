import Q484.HeightFull.N7BasePull25
import Q484.MixedFull.MixedGridWave

namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Division Q484.Main NumberField
open scoped Classical Fin.CommRing

theorem n7FullAddress26 {n l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {F : Type} [Field F] [NumberField F]
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (S : Finset (FullGrid (Fin n ⊕ T) N)) (c : ℕ)
    (good : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (both : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (hs : S.Nonempty)
    (hf : ∀ v (x : FullGrid (Fin n ⊕ T) N), (S.filter fun y => x+y ∈ markedBad (fun t => good (t,v))).card ≤
      (Fintype.card T+1)*(2*c))
    (ha : ∀ v (x : FullGrid (Fin n ⊕ T) N), (S.filter fun y => x+y ∈ markedBad (fun t => both (t,v))).card ≤
      (Fintype.card T+1)*(2*c)) :
    let address := (gridEncoding ιe N).symm
    let sample := S.map (gridEncoding ιe N).toEquiv.toEmbedding
    let bad := fun v => Finset.univ.filter fun i => address i ∈
      markedBad (T := T) (fun t => good (t,v))
    let bad' := fun v => Finset.univ.filter fun i => address i ∈
      markedBad (T := T) (fun t => both (t,v))
    (∀ y, address y = mixedOrder ιe N (Multiplicative.ofAdd y)) ∧
      (∀ y, fullGridEquiv (Fin n ⊕ T) N (address y) ∘ ιe = residuePoint y) ∧
      sample.Nonempty ∧ sample.card = S.card ∧
      (∀ v (x : Fin l → ZMod N), (sample.filter fun y => x+y ∈ bad v).card ≤ (Fintype.card T+1)*(2*c)) ∧
      (∀ v (x : Fin l → ZMod N), (sample.filter fun y => x+y ∈ bad' v).card ≤ (Fintype.card T+1)*(2*c)) := by
  intro address sample bad bad'
  refine ⟨fun _ => rfl,?_,n7BasePull25 address S c good both hs hf ha⟩
  intro y
  have h : fullGridEquiv (Fin n ⊕ T) N (address y) ∘ ιe =
      residuePoint (gridEncoding ιe N (address y)) :=
    ((mixedResidue l N).apply_symm_apply
      (fullGridEquiv (Fin n ⊕ T) N (address y) ∘ ιe)).symm
  unfold address at h ⊢
  rw [AddEquiv.apply_symm_apply] at h
  exact h

#print axioms n7FullAddress26
end Q484.Mixed
