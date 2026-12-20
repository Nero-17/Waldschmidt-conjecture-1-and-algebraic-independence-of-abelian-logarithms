import Q484.MixedFull.TrueTowerFixedSample

namespace Q484.Mixed
open scoped Classical

theorem trimSampleCard {R : ℝ} (hr : 2 ≤ R) :
    ((⌈R^31⌉₊^2 : ℕ) : ℝ) ≤ R^64 := by
  have hp : 1 ≤ R^31 := one_le_pow₀ (by linarith)
  have hu : (⌈R^31⌉₊ : ℝ) ≤ R^32 := by
    rw [pow_succ R 31]
    exact (show (⌈R^31⌉₊ : ℝ) ≤ R^31 * 2 by
      linarith only [hp, Nat.ceil_lt_add_one (zero_le_one.trans hp)]).trans
        (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hp))
  rw [Nat.cast_pow, show 64 = 32*2 from rfl, pow_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hu _

theorem trimSampleBad {X : Type} {s S : Finset X} (sub : s ⊆ S)
    (p : X → Prop) [DecidablePred p] {c : ℕ} (h : (S.filter p).card ≤ c) :
    (s.filter p).card ≤ min c s.card :=
  le_min ((Finset.card_le_card (Finset.filter_subset_filter p sub)).trans h)
    (Finset.card_le_card (Finset.filter_subset _ _))

theorem trimSample {X V W : Type} [Add X] [DecidableEq X] {R : ℝ} (hr : 2 ≤ R)
    {S : Finset X} {size c : ℕ} (hp : size^2 ≤ S.card) (hr' : R^31 ≤ (size:ℝ))
    (bad : V → Finset X) (bad' : W → Finset X)
    (hf : ∀ l x, (S.filter fun y => x+y ∈ bad l).card ≤ c)
    (ha : ∀ l x, (S.filter fun y => x+y ∈ bad' l).card ≤ c) :
    ∃ s : Finset X, s ⊆ S ∧ s.Nonempty ∧ s.card = ⌈R^31⌉₊^2 ∧
      (s.card:ℝ) ≤ R^64 ∧ R^31 ≤ (⌈R^31⌉₊:ℝ) ∧ min c s.card ≤ s.card ∧
      (∀ l x, (s.filter fun y => x+y ∈ bad l).card ≤ min c s.card) ∧
      (∀ l x, (s.filter fun y => x+y ∈ bad' l).card ≤ min c s.card) := by
  obtain ⟨s,sub,eq⟩ := Finset.exists_subset_card_eq
    ((Nat.pow_le_pow_left (Nat.ceil_le.mpr hr') 2).trans hp)
  refine ⟨s,sub,?_,eq,by rw [eq]; exact trimSampleCard hr,Nat.le_ceil _,min_le_right _ _,?_,?_⟩
  · rw [← Finset.card_pos, eq]
    exact pow_pos (Nat.ceil_pos.mpr (pow_pos (by linarith : 0 < R) 31)) _
  · exact fun l x => trimSampleBad sub _ (hf l x)
  · exact fun l x => trimSampleBad sub _ (ha l x)

end Q484.Mixed

open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.Division Q484.Local
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    [NumberField K] {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "G" => FullGrid (Fin n) N
local notation "J" => Option (Fin n)
local notation "A" => Fin n → ZMod N

theorem trueTowerTrimSample {R : ℝ} (hr : 2 ≤ R) (hcard : ⌈R^31⌉₊^2 ≤ Fintype.card I) (T : Type) [Fintype T] [DecidableEq T]
    (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    {g Cinc height : ℕ} {B : ℝ} (hg : 0 < g) (hd : n = 2*g)
    (loci : ∀ S : Finset I, J → Finset (↥S → A))
    (hbad : ∀ S : Finset I, S.card = g+1 → ∀ j,
      (loci S j).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1))))
    (place : Ideal (𝓞 K)) [place.IsMaximal] (c q : ℕ)
    (hq : 0 < q) (hc : 2*c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ 2*c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * Cinc)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) * Fintype.card G) *
      (Fintype.card I).choose c) < q^c)
    (accept : Bool → ↥(receivingPlaces F place) → G → Prop)
    (arch : InfinitePlace F → G → Prop)
    (other : (I → J → A) → Bool → FinitePlace F → G → Prop) :
    let good := fun f (sv : Bool × FinitePlace F) =>
      jointGood place (accept sv.1) (other f sv.1) sv.2
    let embed := gridTorsionEmbed (Fin n) N
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun S => incidenceSamples S (productLoci (loci S)))
    (∀ s v x, (univ.filter fun a : J → A => ¬ accept s v (x + embed a)).card * q ≤
      Fintype.card (J → A)) →
    (∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤
      Fintype.card (J → A)) →
    (∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) →
    (N:ℝ)^height ≤ Real.exp B →
    (∀ f ∉ incidence, Function.Injective f → ∀ s v, v ∉ receivingPlaces F place → ∀ x,
      (univ.filter fun i => ¬ other f s v (x + embed (f i))).card ≤ Fintype.card J * g) →
    ∃ (f : I → J → A) (S : Finset (FullGrid (Fin n ⊕ T) N))
        (both : Bool × InfinitePlace F → G → Prop), f ∉ incidence ∧ Function.Injective f ∧
      S.Nonempty ∧ S.card = ⌈R^31⌉₊^2 ∧ (S.card:ℝ) ≤ R^64 ∧
      R^31 ≤ (⌈R^31⌉₊:ℝ) ∧ min ((Fintype.card T+1)*(2*c)) S.card ≤ S.card ∧
      (∀ y ∈ S, ∀ b : Fin n ⊕ T → ZMod N, Q484.General.markAddEquiv b y = y) ∧
      (∀ l x, (S.filter fun y => x+y ∈ markedBad (fun t => good f (t,l))).card ≤
        min ((Fintype.card T+1)*(2*c)) S.card) ∧
      (∀ (w : ↥(receivingPlaces F place)) x, (S.filter fun y =>
        x+y ∈ markedBad (fun t => accept t w)).card ≤ min ((Fintype.card T+1)*(2*c)) S.card) ∧
      (∀ w x, (S.filter fun y => x+y ∈ markedBad (fun t => both (t,w))).card ≤
        min ((Fintype.card T+1)*(2*c)) S.card) ∧
      (∀ v x, both (false,v) x ↔ arch v x) ∧
      ∀ (v : InfinitePlace F) (b : Bool) z, both (b,v) z →
        rowHeight C (if b then 0 else Q) label z v.embedding ≤ Real.exp B := by

  intro good embed incidence ha hw hheight hB hother
  obtain ⟨f,S,both,hfi,hinj,_,hsz,hfix,hf,hrecv,ha',hb,harch⟩ :=
    trueTowerFixedSample T C Q label hg hd loci hbad place c q hq hc hcg hi hp ht
      accept arch other ha hw hheight hB hother
  obtain ⟨s,sub,heq⟩ := Finset.exists_subset_card_eq (hcard.trans hsz.ge)
  refine ⟨f,s,both,hfi,hinj,?_,heq,by rw [heq]; exact trimSampleCard hr,Nat.le_ceil _,
    min_le_right _ _,fun y hy => hfix y (sub hy),?_,?_,?_,hb,harch⟩
  · rw [← Finset.card_pos, heq]
    exact pow_pos (Nat.ceil_pos.mpr (pow_pos (by linarith : 0 < R) 31)) _
  · exact fun l x => trimSampleBad sub _ (hf l x)
  · exact fun l x => trimSampleBad sub _ (hrecv l x)
  · exact fun l x => trimSampleBad sub _ (ha' l x)

#print axioms trueTowerTrimSample
end Q484.Mixed

