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
    exact le_rfl
  obtain ⟨f,s,hf,_,he,hs,hcard,_,hw⟩ := synchronousSample (NeZero.pos N) (by decide : 0 < 1)
    hA (orbitShiftEmbed e) loci hl (∅ : Finset Empty) c q hq (by simpa using hc)
    (by simpa using hj) (by simpa using hi) (by simpa using hp) (W:=W) (by simpa using ht)
    (fun _ _ => True) (fun w x => x ∉ bad w) (fun _ _ _ => True)
    (fun v => nomatch v.val) (by simpa [orbitShiftEmbed] using hb)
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
    · rw [hz,h]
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
    simp [orbitShiftEmbed,orbitShiftRow]
  · simpa using hw

end
#print axioms orbitShiftSelect
end Q484.Height

