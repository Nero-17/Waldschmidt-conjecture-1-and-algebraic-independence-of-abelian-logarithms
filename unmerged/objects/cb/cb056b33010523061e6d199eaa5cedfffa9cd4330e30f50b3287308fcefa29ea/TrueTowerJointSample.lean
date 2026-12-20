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

theorem trueTowerJointSample (T : Type) [Fintype T] [DecidableEq T]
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
  obtain ⟨f,S,both,hf,hfi,hn,hcard,hfin,hinf,hfalse,hbound⟩ :=
    markedArchSample T C Q label hg hd loci hbad recv c q hq hc hcg hi hp ht
      acc arch good (fun v => ha v.val.1 ⟨v.val.2,(mem_product.mp v.property).2⟩)
      hw hheight hB hrecv hout
  refine ⟨f,S,both,hf,hfi,hn,hcard,hfin,?_,hinf,hfalse,hbound⟩
  intro w x
  rw [← trueTowerMarkedJoint (T := T) place accept (other f) w]
  exact hfin w.val x

#print axioms trueTowerJointSample
end Q484.Mixed
