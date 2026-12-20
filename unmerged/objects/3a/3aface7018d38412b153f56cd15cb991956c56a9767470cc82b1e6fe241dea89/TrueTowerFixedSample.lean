import Q484.General.MarkAutomorphism
import Q484.MixedFull.TrueTowerMarkedBlock
import Q484.MixedFull.MarkedArchSample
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

theorem trueTowerFixedSample (T : Type) [Fintype T] [DecidableEq T]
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
      S.Nonempty ∧ S.card = Fintype.card I ∧
      (∀ y ∈ S, ∀ b : Fin n ⊕ T → ZMod N, Q484.General.markAddEquiv b y = y) ∧
      (∀ l x, (S.filter fun y => x+y ∈ markedBad (fun t => good f (t,l))).card ≤
        (Fintype.card T+1)*(2*c)) ∧
      (∀ (w : ↥(receivingPlaces F place)) x, (S.filter fun y =>
        x+y ∈ markedBad (fun t => accept t w)).card ≤ (Fintype.card T+1)*(2*c)) ∧
      (∀ w x, (S.filter fun y => x+y ∈ markedBad (fun t => both (t,w))).card ≤
        (Fintype.card T+1)*(2*c)) ∧
      (∀ v x, both (false,v) x ↔ arch v x) ∧
      ∀ (v : InfinitePlace F) (b : Bool) z, both (b,v) z →
        rowHeight C (if b then 0 else Q) label z v.embedding ≤ Real.exp B := by
  intro good embed incidence ha hw hheight hB hother
  let recv := receivingPlaces F place
  let acc := fun v : ↥((univ : Finset Bool) ×ˢ recv) =>
    accept v.val.1 ⟨v.val.2,(mem_product.mp v.property).2⟩
  have hrecv (f : I → J → A) (_ : f ∉ incidence) (_ : Function.Injective f)
      (v : ↥((univ : Finset Bool) ×ˢ recv)) x (hx : acc v x) : good f v.val x :=
    (jointGood_accept place (accept v.val.1) (other f v.val.1)
      ⟨v.val.2,(mem_product.mp v.property).2⟩ x).mpr hx
  have hout (f : I → J → A) (hf : f ∉ incidence) (hi' : Function.Injective f)
      (l : Bool × FinitePlace F) (hl : l ∉ ((univ : Finset Bool) ×ˢ recv)) (x : G) :
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g := by
    have hn : l.2 ∉ receivingPlaces F place := fun h => hl (mem_product.mpr ⟨mem_univ _,h⟩)
    simp only [good,jointGood_other place _ _ l.2 hn]
    exact hother f hf hi' l.1 l.2 hn x
  obtain ⟨both,hboth,hfalse,hbound⟩ := markedArchFromGrid C Q label arch hw hheight hB
  have hA : Fintype.card A = N^(2*g) := by rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,hd]
  obtain ⟨f,S,hf,hfi,hS,hn,hcard,hfin,hinf⟩ :=
    synchronousSample (NeZero.pos N) hg hA embed loci hbad ((univ : Finset Bool) ×ˢ recv) (2*c) q
      hq hc hcg hi hp (markedSampleDouble_card (W := InfinitePlace F) recv ht)
      acc both good (fun v => ha v.val.1 ⟨v.val.2,(mem_product.mp v.property).2⟩)
      hboth hrecv hout
  refine ⟨f,S.map (mixedHeightLift T),both,hf,hfi,hn.map,by rw [card_map,hcard],
    ?_,?_,?_,?_,hfalse,hbound⟩
  · intro y hy b
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    rw [hS] at hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    rw [Q484.General.markAddEquiv_apply]
    have he : (mixedHeightLift T (embed (f i))).1 = 0 := rfl
    simp [he] <;> rfl
  · exact fun l => markedSample _ _ (fun b => hfin (b,l))
  · intro w x
    rw [← trueTowerMarkedJoint (T := T) place accept (other f) w]
    exact markedSample _ _ (fun b => hfin (b,w.val)) x
  · exact fun w => markedSample _ _ (fun b => hinf (b,w))

theorem trueTowerFixedFilter {T : Type} [Fintype T] [DecidableEq T]
    (S bad : Finset (FullGrid (Fin n ⊕ T) N))
    (fixed : ∀ y ∈ S, ∀ b : Fin n ⊕ T → ZMod N, Q484.General.markAddEquiv b y = y)
    {count : ℕ} (hs : ∀ x, (S.filter fun y => x+y ∈ bad).card ≤ count)
    (b : Fin n ⊕ T → ZMod N) (x : FullGrid (Fin n ⊕ T) N) :
    (S.filter fun y => Q484.General.markAddEquiv b (x+y) ∈ bad).card ≤ count ∧
    (S.filter fun y => (Q484.General.markAddEquiv b).symm (x+y) ∈ bad).card ≤ count := by
  constructor
  · refine (Finset.card_le_card ?_).trans (hs (Q484.General.markAddEquiv b x))
    intro y hy
    obtain ⟨hm,h⟩ := mem_filter.mp hy
    rw [map_add,fixed y hm b] at h
    exact mem_filter.mpr ⟨hm,h⟩
  · refine (Finset.card_le_card ?_).trans (hs ((Q484.General.markAddEquiv b).symm x))
    intro y hy
    obtain ⟨hm,h⟩ := mem_filter.mp hy
    have he : (Q484.General.markAddEquiv b).symm y = y := by
      exact (Q484.General.markAddEquiv b).symm_apply_eq.mpr (fixed y hm b).symm
    rw [map_add,he] at h
    exact mem_filter.mpr ⟨hm,h⟩

#print axioms trueTowerFixedFilter
#print axioms trueTowerFixedSample
end Q484.Mixed

