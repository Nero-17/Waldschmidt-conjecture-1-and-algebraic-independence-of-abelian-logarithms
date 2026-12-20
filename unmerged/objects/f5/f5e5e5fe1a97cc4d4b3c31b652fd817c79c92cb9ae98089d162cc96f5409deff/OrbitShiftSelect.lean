import Q484.HeightFull.OrbitPureCorrection
import Q484.Local.SynchronousSample
namespace Q484.Height
open Q484.Crystal Q484.Local Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {I : Type} [LinearOrder I] [Fintype I] {N d : ℕ} [NeZero N]
    (e : Fin d ≃ Col I (PairIndex I))
local notation "Rows" => (Fin d → ZMod N)
local notation "J" => (I ⊕ (Bool × Fin 2))
local notation "A" => (ZMod N × ZMod N)

def orbitShiftPair (j : J) (x : Rows) : A :=
  match j with
  | .inl i => (x (e.symm (.log i 0)), x (e.symm (.log i 1)))
  | .inr p => purePair e p.1 p.2 x

def orbitShiftRow (a : J → A) (i : Fin d) : ZMod N :=
  match e i with
  | .log j b => if b = 0 then (a (.inl j)).1 else (a (.inl j)).2
  | .moving b j => if b = 0 then (a (.inr (true,j))).1 else (a (.inr (true,j))).2
  | .fixed b j => if b = 0 then (a (.inr (false,j))).1 else (a (.inr (false,j))).2
  | _ => 0

theorem orbitShiftRow_read (a : J → A) (j : J) : orbitShiftPair e j (orbitShiftRow e a) = a j := by
  rcases j with j | ⟨s,j⟩
  · simp [orbitShiftPair,orbitShiftRow]
  · cases s <;> simp [orbitShiftPair,purePair,orbitShiftRow]

def orbitShiftEmbed : (J → A) ↪ Rows where
  toFun := orbitShiftRow e
  inj' := by
    intro a b h
    funext j
    rw [← orbitShiftRow_read e a j,h,orbitShiftRow_read]

theorem orbitShiftSelect {W : Type} [Fintype W] {t : ℕ} [NeZero t]
    (c q : ℕ) (hq : 0 < q) (hc : c ≤ t) (hj : Fintype.card J ≤ c)
    (hi : 3 * (t.choose 2 * Fintype.card J) < N^2)
    (hp : 3 * (t*t) < Fintype.card (J → A))
    (ht : 3 * ((Fintype.card W * Fintype.card Rows) * t.choose c) < q^c)
    (bad : W → Finset Rows)
    (hb : ∀ w x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad w).card * q ≤
      Fintype.card (J → A)) :
    ∃ s : Finset Rows, s.Nonempty ∧ s.card = t ∧
      (∀ j, Set.InjOn (orbitShiftPair (N:=N) e j) ↑s) ∧
      (∀ side j, Set.InjOn (purePair (N:=N) e side j) ↑s) ∧
      (∀ x ∈ s, x (e.symm .scalar) = 0 ∧ ∀ j, x (e.symm (.center j)) = 0) ∧
      ∀ w x, (s.filter fun y => x+y ∈ bad w).card ≤ c := by
  let loci := fun (K : Finset (Fin t)) (_ : J) => (univ : Finset A).image (fun a => fun _ : ↥K => a)
  have hA : Fintype.card A = N^(2*1) := by simp [ZMod.card,pow_two]
  have hl (K : Finset (Fin t)) (_ : K.card = 1+1) (j : J) :
      (loci K j).card ≤ 1 * N ^ (2 * (1 + (1+1)*(1-1))) := by
    refine card_image_le.trans ?_
    rw [card_univ,hA,one_mul]

  obtain ⟨f,s,hf,_,he,hs,hcard,_,hw⟩ := synchronousSample (NeZero.pos N) (by decide : 0 < 1)
    hA (orbitShiftEmbed e) loci hl (∅ : Finset Empty) c q hq (by simpa using hc)
    (by simpa using hj) (by simpa using hi) (by simpa using hp) (W:=W) (by simpa using ht)
    (fun _ _ => True) (fun w x => x ∉ bad w) (fun _ _ _ => True)
    (fun v => nomatch v.val) (by
      intro w x
      refine (Nat.mul_le_mul_right _ (card_le_card ?_)).trans (hb w x)
      intro a ha
      simp only [mem_filter,mem_univ,true_and,not_not] at ha
      exact mem_filter.mpr ⟨mem_univ _,ha⟩)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ l => nomatch l)
  have hinj (j : J) : Function.Injective (fun i => f i j) := by
    intro i k h
    by_contra hn
    apply hf
    refine mem_biUnion.mpr ⟨{i,k},mem_powersetCard.mpr ⟨subset_univ _,by simp [hn]⟩,
      mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr
        ⟨mem_univ _,mem_image.mpr ⟨f k j,mem_univ _,?_⟩⟩⟩⟩⟩
    funext z
    have hz := z.property
    simp only [mem_insert,mem_singleton] at hz
    change f k j = f z.val j
    rcases hz with hz | hz
    · rw [hz]; exact h.symm
    · rw [hz]
  have hpair (j : J) : Set.InjOn (orbitShiftPair (N:=N) e j) ↑s := by
    rw [he]
    intro x hx y hy h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    change orbitShiftPair e j (orbitShiftRow e (f i)) = orbitShiftPair e j (orbitShiftRow e (f l)) at h
    rw [orbitShiftRow_read,orbitShiftRow_read] at h
    rw [hinj j h]
  refine ⟨s,hs,by simpa using hcard,hpair,fun side j => hpair (.inr (side,j)),?_,?_⟩
  · rw [he]
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    change orbitShiftRow e (f i) (e.symm .scalar) = 0 ∧ ∀ j, orbitShiftRow e (f i) (e.symm (.center j)) = 0
    simp [orbitShiftRow]
  · simpa using hw

theorem orbitShiftGeometric (s : Finset Rows) (hs : ∀ j, Set.InjOn (orbitShiftPair (N:=N) e j) ↑s)
    (x : Rows) (bad : Finset Rows) (loci : J → Finset A)
    (cover : ∀ y ∈ s, x+y ∈ bad → ∃ j, orbitShiftPair e j (x+y) ∈ loci j) :
    (s.filter fun y => x+y ∈ bad).card ≤ ∑ j, (loci j).card := by
  let z := fun j => s.filter fun y => orbitShiftPair e j (x+y) ∈ loci j
  have sub : (s.filter fun y => x+y ∈ bad) ⊆ univ.biUnion z := by
    intro y hy
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    obtain ⟨j,hj⟩ := cover y hy hb
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hy,hj⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro j _
  have add (y : Rows) : orbitShiftPair e j (x+y) = orbitShiftPair e j x + orbitShiftPair e j y := by
    rcases j with j | ⟨b,j⟩ <;> rfl
  apply card_le_card_of_injOn (fun y => orbitShiftPair e j (x+y))
  · exact fun y hy => (mem_filter.mp hy).2
  intro y hy w hw he
  change orbitShiftPair e j (x+y) = orbitShiftPair e j (x+w) at he
  rw [add,add] at he
  exact hs j (mem_filter.mp hy).1 (mem_filter.mp hw).1 (add_left_cancel he)

theorem orbitShiftJoint {L W : Type} [Fintype W] (recv : Finset L) {t : ℕ} [NeZero t]
    (c q : ℕ) (hq : 0 < q) (hc : c ≤ t) (hj : Fintype.card J ≤ c)
    (hi : 3 * (t.choose 2 * Fintype.card J) < N^2)
    (hp : 3 * (t*t) < Fintype.card (J → A))
    (ht : 3 * (((recv.card + Fintype.card W) * Fintype.card Rows) * t.choose c) < q^c)
    (bad : L → Finset Rows) (arch : W → Finset Rows)
    (ha : ∀ w x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ arch w).card * q ≤
      Fintype.card (J → A))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : J → A => x + orbitShiftRow e a ∈ bad w).card * q ≤
      Fintype.card (J → A))
    (loci : L → Rows → J → Finset A)
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) :
    ∃ s : Finset Rows, s.Nonempty ∧ s.card = t ∧
      (∀ j, Set.InjOn (orbitShiftPair (N:=N) e j) ↑s) ∧
      (∀ side j, Set.InjOn (purePair (N:=N) e side j) ↑s) ∧
      (∀ x ∈ s, x (e.symm .scalar) = 0 ∧ ∀ j, x (e.symm (.center j)) = 0) ∧
      (∀ w x, (s.filter fun y => x+y ∈ arch w).card ≤ c) ∧
      ∀ w x, (s.filter fun y => x+y ∈ bad w).card ≤ c := by
  let both : (↥recv ⊕ W) → Finset Rows := Sum.elim (fun l => bad l.val) arch
  obtain ⟨s,hs,hn,hinj,hpure,hz,hb'⟩ := orbitShiftSelect e c q hq hc hj hi hp
    (W:=↥recv ⊕ W) (by simpa only [Fintype.card_sum,Fintype.card_coe] using ht)
    both (by
      rintro (l | w)
      · exact hb l.val l.property
      · exact ha w)
  refine ⟨s,hs,hn,hinj,hpure,hz,fun w => hb' (.inr w),?_⟩
  intro l x
  by_cases h : l ∈ recv
  · exact hb' (.inl ⟨l,h⟩) x
  exact (orbitShiftGeometric e s hinj x (bad l) (loci l x)
    (fun y hy => ho l h x y (hz y hy).1 (hz y hy).2)).trans (hl l h x)

end
#print axioms orbitShiftJoint
#print axioms orbitShiftGeometric
#print axioms orbitShiftSelect
end Q484.Height

