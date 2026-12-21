import Q484.MixedFull.MixedRowHeight

namespace Q484.Mixed
open Q484.Readout Finset
open scoped Classical Fin.CommRing
noncomputable section
variable {n N : ℕ} {T : Type} [NeZero N]

def mixedHeightLift (T : Type) : FullGrid (Fin n) N ↪ FullGrid (Fin n ⊕ T) N where
  toFun s := (s.1, Sum.elim s.2.1 0,
    Sum.elim (fun i => Sum.elim (s.2.2 i) 0) (fun _ => Sum.elim s.2.1 0))
  inj' := by
    intro x y h
    exact congrArg (mixedHeightProj (none : Option T)) h

theorem mixedHeightProj_lift (a : Option T) (x : FullGrid (Fin n) N) :
    mixedHeightProj a (mixedHeightLift T x) = x := by
  cases a <;> rfl

theorem mixedHeightSample [Fintype T] [DecidableEq T]
    (bad sample : Finset (FullGrid (Fin n) N))
    {c : ℕ} (hs : ∀ z, (sample.filter fun y => z+y ∈ bad).card ≤ c)
    (x : FullGrid (Fin n ⊕ T) N) :
    ((sample.map (mixedHeightLift T)).filter fun y => x+y ∈ mixedHeightBad bad).card ≤
      (Fintype.card T+1)*c := by
  refine mixedHeightBad_sample bad _ ?_ x
  intro a z
  rw [Finset.filter_map, Finset.card_map]
  simpa only [Function.comp_def,mixedHeightProj_lift] using hs z

theorem mixedHeightSample_general [Fintype T] [DecidableEq T]
    (bad sample : Finset (FullGrid (Fin n) N))
    (lift : FullGrid (Fin n) N ↪ FullGrid (Fin n ⊕ T) N)
    (hl : ∀ a : Option T, ∀ y ∈ sample, mixedHeightProj a (lift y) = y)
    {c : ℕ} (hs : ∀ z, (sample.filter fun y => z+y ∈ bad).card ≤ c)
    (x : FullGrid (Fin n ⊕ T) N) :
    ((sample.map lift).filter fun y => x+y ∈ mixedHeightBad bad).card ≤
      (Fintype.card T+1)*c := by
  refine mixedHeightBad_sample bad _ ?_ x
  intro a z
  rw [Finset.filter_map,Finset.card_map]
  refine (card_le_card ?_).trans (hs z)
  intro y hy
  obtain ⟨hm,he⟩ := mem_filter.mp hy
  change z + mixedHeightProj a (lift y) ∈ bad at he
  rw [hl a y hm] at he
  exact mem_filter.mpr ⟨hm,he⟩

end
end Q484.Mixed
