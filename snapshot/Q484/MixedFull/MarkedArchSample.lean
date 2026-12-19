import Q484.MixedFull.MarkedSampleDouble
import Q484.MixedFull.MarkedSynchronousSample
import Q484.MixedFull.MarkedArchScale

open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.Division Q484.Local
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    {I L : Type} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "G" => FullGrid (Fin n) N
local notation "J" => Option (Fin n)
local notation "A" => Fin n → ZMod N

theorem markedArchSample (T : Type) [Fintype T] [DecidableEq T]
    (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    {g Cinc height : ℕ} {B : ℝ} (hg : 0 < g) (hd : n = 2*g)
    (loci : ∀ S : Finset I, J → Finset (↥S → A))
    (hbad : ∀ S : Finset I, S.card = g+1 → ∀ j,
      (loci S j).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1))))
    (recv : Finset L) (c q : ℕ)
    (hq : 0 < q) (hc : 2*c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ 2*c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * Cinc)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (((recv.card + Fintype.card (InfinitePlace F)) * Fintype.card G) *
      (Fintype.card I).choose c) < q^c)
    (accept : ↥((univ : Finset Bool) ×ˢ recv) → G → Prop)
    (arch : InfinitePlace F → G → Prop)
    (good : (I → J → A) → Bool × L → G → Prop) :
    let embed := gridTorsionEmbed (Fin n) N
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun S => incidenceSamples S (productLoci (loci S)))
    (∀ v x, (univ.filter fun a : J → A => ¬ accept v (x + embed a)).card * q ≤
      Fintype.card (J → A)) →
    (∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤
      Fintype.card (J → A)) →
    (∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) →
    (N:ℝ)^height ≤ Real.exp B →
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥((univ : Finset Bool) ×ˢ recv)) x,
      accept v x → good f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ ((univ : Finset Bool) ×ˢ recv), ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    ∃ (f : I → J → A) (S : Finset (FullGrid (Fin n ⊕ T) N))
        (both : Bool × InfinitePlace F → G → Prop), f ∉ incidence ∧ Function.Injective f ∧
      S.Nonempty ∧ S.card = Fintype.card I ∧
      (∀ l x, (S.filter fun y => x+y ∈ markedBad (fun t => good f (t,l))).card ≤
        (Fintype.card T+1)*(2*c)) ∧
      (∀ w x, (S.filter fun y => x+y ∈ markedBad (fun t => both (t,w))).card ≤
        (Fintype.card T+1)*(2*c)) ∧
      (∀ v x, both (false,v) x ↔ arch v x) ∧
      ∀ (v : InfinitePlace F) (b : Bool) z, both (b,v) z →
        rowHeight C (if b then 0 else Q) label z v.embedding ≤ Real.exp B := by
  intro embed incidence ha hw hheight hB hrecv hother
  obtain ⟨both,hboth,hfalse,hbound⟩ := markedArchFromGrid C Q label arch hw hheight hB
  obtain ⟨f,S,hf,hfi,hn,hcard,hfin,hinf⟩ :=
    markedSynchronousSample T hg hd loci hbad ((univ : Finset Bool) ×ˢ recv) (2*c) q
      hq hc hcg hi hp (markedSampleDouble_card (W := InfinitePlace F) recv ht)
      accept both good ha hboth hrecv hother
  exact ⟨f,S,both,hf,hfi,hn,hcard,hfin,hinf,hfalse,hbound⟩

#print axioms markedArchSample
end Q484.Mixed
