import Q484.SignedFull.DirectTrimSample
import Q484.MixedFull.MarkedSampleEventually
open CategoryTheory AlgebraicGeometry NumberField Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open Q484.Geometry Q484.Readout Q484.Division Q484.Local
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
open Q484.Scales Filter
theorem realSampleEventually {K : Type} [Field K] [NumberField K]
    (place : Ideal (𝓞 K)) [place.IsMaximal] {n k g : ℕ} (hg : 0 < g) (hd : n = 2*g)
    (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (r Cinc height : ℕ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let N := m^k
    let q := ⌊(N:ℝ)^δ⌋₊
    let c := markedSampleCount n g r δ
    let B := R^2
    let I := Fin (⌈R^31⌉₊^2)
    let J := Option (Fin n)
    let A := Fin n → ZMod N
    ∀ [NeZero N],
    let G := FullGrid (Fin n) N
    ∀ {F : Type} [Field F] [NumberField F] [Algebra K F],
    2 ≤ R → Module.finrank ℚ F ≤ N^r →
    ∀ {V : AbelianVariety K} {E : VectorExtension V}
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (T : Type) [Fintype T] [DecidableEq T]
    (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    
    (loci : ∀ S : Finset I, J → Finset (↥S → A))
    (hbad : ∀ S : Finset I, S.card = g+1 → ∀ j,
      (loci S j).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1))))
    (accept : Bool → ↥(receivingPlaces F place) → G → Prop)
    (arch : InfinitePlace F → G → Prop)
    (other : (I → J → A) → Bool → FinitePlace F → G → Prop),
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
  filter_upwards [markedSampleEventually place (by omega : 0 < n) hk hδ hδ' g r Cinc height] with m h
  intro R N q c B I J A inst G F _ _ _ hr hF V E base ρ _ T _ _ C Q label loci hbad accept arch other
  intro good embed incidence ha hw hh ho
  have hcard : Fintype.card I = ⌈R^31⌉₊^2 := Fintype.card_fin _
  haveI : Nonempty I := Fin.pos_iff_nonempty.mp (pow_pos (Nat.ceil_pos.mpr
    (pow_pos (by linarith : 0 < R) 31)) 2)
  obtain ⟨hq,hc,hcg,hi,hp,ht,hB⟩ := h hF
  exact trueTowerTrimSample hr hcard.ge T C Q label hg hd loci hbad place c q hq
    (by rw [hcard]; exact hc) hcg (by rw [hcard]; exact hi) (by rw [hcard]; exact hp)
    (by rw [hcard]; exact ht) accept arch other ha hw hh hB ho

#print axioms realSampleEventually
end Q484.Mixed

