import Q484.MixedFull.TrueTowerJointSample

namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Division NumberField
open scoped Classical

theorem n7BasePullCount25 {G H : Type} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [DecidableEq G] [DecidableEq H]
    (address : G ≃+ H) (S bad : Finset H) (x : G) :
    ((S.map address.symm.toEquiv.toEmbedding).filter fun y =>
      x + y ∈ (Finset.univ.filter fun i => address i ∈ bad)).card =
    (S.filter fun y => address x + y ∈ bad).card := by
  let right := S.filter fun y => address x + y ∈ bad
  refine Eq.trans ?_ (show (right.map address.symm.toEquiv.toEmbedding).card =
    right.card by rw [Finset.card_map])
  apply congrArg Finset.card
  ext z
  simp only [right, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, map_add]
  change ((∃ y ∈ S, address.symm y = z) ∧ address x + address z ∈ bad) ↔
    ∃ y, (y ∈ S ∧ address x + y ∈ bad) ∧ address.symm y = z
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,h⟩
    exact ⟨y,⟨hy,by simpa only [AddEquiv.apply_symm_apply] using h⟩,rfl⟩
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,by simpa only [AddEquiv.apply_symm_apply] using h⟩

theorem n7BasePull25 {n l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
    {F : Type} [Field F] [NumberField F]
    (address : (Fin l → ZMod N) ≃+ FullGrid (Fin n ⊕ T) N)
    (S : Finset (FullGrid (Fin n ⊕ T) N)) (c : ℕ)
    (good : Bool × FinitePlace F → FullGrid (Fin n) N → Prop)
    (both : Bool × InfinitePlace F → FullGrid (Fin n) N → Prop)
    (hs : S.Nonempty)
    (hf : ∀ v (x : FullGrid (Fin n ⊕ T) N), (S.filter fun y => x+y ∈ markedBad (fun t => good (t,v))).card ≤
      (Fintype.card T+1)*(2*c))
    (ha : ∀ v (x : FullGrid (Fin n ⊕ T) N), (S.filter fun y => x+y ∈ markedBad (fun t => both (t,v))).card ≤
      (Fintype.card T+1)*(2*c)) :
    let sample := S.map address.symm.toEquiv.toEmbedding
    let bad := fun v => Finset.univ.filter fun i => address i ∈
      markedBad (T := T) (fun t => good (t,v))
    let bad' := fun v => Finset.univ.filter fun i => address i ∈
      markedBad (T := T) (fun t => both (t,v))
    sample.Nonempty ∧ sample.card = S.card ∧
      (∀ v (x : Fin l → ZMod N), (sample.filter fun y => x+y ∈ bad v).card ≤ (Fintype.card T+1)*(2*c)) ∧
      (∀ v (x : Fin l → ZMod N), (sample.filter fun y => x+y ∈ bad' v).card ≤ (Fintype.card T+1)*(2*c)) := by
  intro sample bad bad'
  refine ⟨?_,by unfold sample; rw [Finset.card_map],?_,?_⟩
  · obtain ⟨y,hy⟩ := hs
    exact ⟨_,Finset.mem_map.mpr ⟨y,hy,rfl⟩⟩
  · intro v x
    refine le_trans ?_ (hf v (address x))
    have transport (s : Finset (Fin l → ZMod N)) :
        s.card = (s.map address.toEquiv.toEmbedding).card := by rw [Finset.card_map]
    refine le_trans (transport _).le (Finset.card_le_card ?_)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hsample,hbad⟩ := Finset.mem_filter.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hsample
    have keep := (Finset.mem_filter.mp hbad).2
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · change address (address.symm w) ∈ S
      rwa [address.apply_symm_apply]
    · rw [map_add] at keep
      exact keep
  · intro v x
    refine le_trans ?_ (ha v (address x))
    have transport (s : Finset (Fin l → ZMod N)) :
        s.card = (s.map address.toEquiv.toEmbedding).card := by rw [Finset.card_map]
    refine le_trans (transport _).le (Finset.card_le_card ?_)
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hsample,hbad⟩ := Finset.mem_filter.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hsample
    have keep := (Finset.mem_filter.mp hbad).2
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · change address (address.symm w) ∈ S
      rwa [address.apply_symm_apply]
    · rw [map_add] at keep
      exact keep

#print axioms n7BasePull25
end Q484.Mixed
