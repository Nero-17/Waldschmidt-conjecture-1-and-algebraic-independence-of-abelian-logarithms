import Q484.Local.SynchronousSample

namespace Q484.HeightGrid
open Q484.Local Finset
open scoped Classical
set_option maxHeartbeats 2200000

theorem rank61SingleThin {R L W : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]
    [Fintype W] {N t : ℕ} [NeZero N] [NeZero t]
    (s : Finset R) (hs : s.card = N^2) (recv : Finset L)
    (bad : L → Finset R) (arch : W → Finset R) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ t) (hc₀ : 1 ≤ c)
    (hp : 3 * (t*t) < N^2)
    (ht : 3 * (((recv.card + Fintype.card W) * Fintype.card R) * t.choose c) < q^c)
    (hr : ∀ l ∈ recv, ∀ x, (s.filter fun y => x+y ∈ bad l).card * q ≤ N^2)
    (ha : ∀ w x, (s.filter fun y => x+y ∈ arch w).card * q ≤ N^2)
    (hf : ∀ l ∉ recv, ∀ x, (s.filter fun y => x+y ∈ bad l).card ≤ c) :
    ∃ S : Finset R, S ⊆ s ∧ S.card = t ∧
      (∀ l x, (S.filter fun y => x+y ∈ bad l).card ≤ c) ∧
      ∀ w x, (S.filter fun y => x+y ∈ arch w).card ≤ c := by
  let A := ZMod N × ZMod N
  have hA : Fintype.card A = N^(2*1) := by simp [A,ZMod.card,pow_two]
  have hU : Fintype.card (Unit → A) = N^2 := by simp [Fintype.card_fun,hA]
  let eq : (Unit → A) ≃ ↥s := Fintype.equivOfCardEq (by rw [hU,Fintype.card_coe,hs])
  let emb : (Unit → A) ↪ R := ⟨fun a => (eq a).val,fun _ _ h => eq.injective (Subtype.ext h)⟩
  have mem (a) : emb a ∈ s := (eq a).property
  let both : (↥recv ⊕ W) → Finset R := Sum.elim (fun v => bad v.val) arch
  suffices ∀ accept : (↥recv ⊕ W) → R → Prop, (∀ v y, ¬ accept v y ↔ y ∈ both v) →
      ∃ S : Finset R, S ⊆ s ∧ S.card = t ∧
        (∀ l x, (S.filter fun y => x+y ∈ bad l).card ≤ c) ∧
        ∀ w x, (S.filter fun y => x+y ∈ arch w).card ≤ c by
    exact this (fun w x => x ∉ both w) (fun _ _ => not_not)
  intro accept test
  have freq (v : ↥recv ⊕ W) (x : R) :
      (univ.filter fun a => ¬ accept v (x + emb a)).card * q ≤ Fintype.card (Unit → A) := by
    rw [hU]
    have b : (s.filter fun y => x+y ∈ both v).card * q ≤ N^2 := by
      cases v with
      | inl l => exact hr l.val l.property x
      | inr w => exact ha w x
    refine le_trans (Nat.mul_le_mul_right _ ?_) b
    refine card_le_card_of_injOn emb ?_ (emb.injective.injOn)
    intro a h
    exact mem_filter.mpr ⟨mem a,(test v _).mp (mem_filter.mp h).2⟩
  let loci := fun (K : Finset (Fin t)) (_ : Unit) => (∅ : Finset (↥K → A))
  obtain ⟨f,S,_,_,he,_,hcard,_,good⟩ := placeSelection (NeZero.pos N) (by decide : 0 < 1)
    hA emb loci (C:=0) (by simp [loci]) (∅ : Finset Empty) c q hq (by simpa using hc)
    (by simpa using hc₀) (by simp [NeZero.pos N]) (by rw [hU,Fintype.card_fin]; exact hp)
    (W:=↥recv ⊕ W) (by simpa [Fintype.card_sum] using ht)
    (fun _ _ => True) accept (fun _ _ _ => True)
    (fun v => nomatch v.val) freq (fun _ _ _ _ _ _ => trivial) (fun _ _ _ l => nomatch l)
  have hsub : S ⊆ s := by
    rw [he]
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem _
  have keep (v : ↥recv ⊕ W) (x : R) : (S.filter fun y => x+y ∈ both v).card ≤ c := by
    refine le_trans (card_le_card ?_) (good v x)
    intro y hy
    obtain ⟨hY,hb⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hY,(test v _).mpr hb⟩
  refine ⟨S,hsub,by simpa using hcard,?_,fun w => keep (.inr w)⟩
  intro l x
  by_cases hl : l ∈ recv
  · exact keep (.inl ⟨l,hl⟩) x
  · refine le_trans (card_le_card ?_) (hf l hl x)
    intro y hy
    obtain ⟨hY,hb⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hsub hY,hb⟩

#print axioms rank61SingleThin
end Q484.HeightGrid