import Q484.MixedFull.MarkedSampleEventually
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Mixed
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main Q484.Scales
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

theorem markedArchEventually {K : Type} [Field K] [NumberField K]
    (place : Ideal (𝓞 K)) [place.IsMaximal]
    {n k g : ℕ} (hg : 0 < g) (hd : n = 2*g) (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (r Cinc height : ℕ)
    (T : Type) [Fintype T] [DecidableEq T]
    {V : AbelianVariety K} {E : VectorExtension V}
    {base : fieldSource K ⟶ E.total} {ρ : Type} [Fintype ρ]
    (C : RegularChart E.total base ρ) :
    ∀ᶠ m : ℕ in atTop,
    let N := m^k
    let q := ⌊(N:ℝ)^δ⌋₊
    let s := ⌈smoothR m^31⌉₊^2
    let c := markedSampleCount n g r δ
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra K F],
    Module.finrank ℚ F ≤ N^r →
    let recv := receivingPlaces F place
    ∀ {I : Type} [Fintype I] [DecidableEq I] [Nonempty I], Fintype.card I = s →
    ∀ (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (loci : ∀ S : Finset I, (Option (Fin n)) → Finset (↥S → (Fin n → ZMod N)))
    (hbad : ∀ S : Finset I, S.card = g+1 → ∀ j,
      (loci S j).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1))))
    (accept : ↥((univ : Finset Bool) ×ˢ recv) → (FullGrid (Fin n) N) → Prop)
    (arch : InfinitePlace F → (FullGrid (Fin n) N) → Prop)
    (good : (I → (Option (Fin n)) → (Fin n → ZMod N)) → Bool × (FinitePlace F) → (FullGrid (Fin n) N) → Prop),
    let embed := gridTorsionEmbed (Fin n) N
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun S => incidenceSamples S (productLoci (loci S)))
    (∀ v x, (univ.filter fun a : (Option (Fin n)) → (Fin n → ZMod N) => ¬ accept v (x + embed a)).card * q ≤
      Fintype.card ((Option (Fin n)) → (Fin n → ZMod N))) →
    (∀ w x, (univ.filter fun a : (Option (Fin n)) → (Fin n → ZMod N) => ¬ arch w (x + embed a)).card * q ≤
      Fintype.card ((Option (Fin n)) → (Fin n → ZMod N))) →
    (∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) →
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥((univ : Finset Bool) ×ˢ recv)) x,
      accept v x → good f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ ((univ : Finset Bool) ×ˢ recv), ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card (Option (Fin n)) * g) →
    ∃ (f : I → (Option (Fin n)) → (Fin n → ZMod N)) (S : Finset (FullGrid (Fin n ⊕ T) N))
        (both : Bool × InfinitePlace F → (FullGrid (Fin n) N) → Prop), f ∉ incidence ∧ Function.Injective f ∧
      S.Nonempty ∧ S.card = Fintype.card I ∧
      (∀ l x, (S.filter fun y => x+y ∈ markedBad (fun t => good f (t,l))).card ≤
        (Fintype.card T+1)*(2*c)) ∧
      (∀ w x, (S.filter fun y => x+y ∈ markedBad (fun t => both (t,w))).card ≤
        (Fintype.card T+1)*(2*c)) ∧
      (∀ v x, both (false,v) x ↔ arch v x) ∧
      ∀ (v : InfinitePlace F) (b : Bool) z, both (b,v) z →
        rowHeight C (if b then 0 else Q) label z v.embedding ≤ Real.exp (smoothR m ^ 2) := by
  filter_upwards [markedSampleEventually place (n := n) (by omega) hk hδ hδ' g r Cinc height] with m h
  intro N q s c inst F fF nf alg hF recv I fi di ni hI Q label loci hbad accept arch good
  intro embed incidence ha hw hheight hrecv hother
  obtain ⟨hq,hc,hcg,hi,hp,ht,hB⟩ := h (F := F) hF
  change 2*c ≤ s at hc
  change 3 * (s.choose (g+1) * (Fintype.card (Option (Fin n))*Cinc)) < N^2 at hi
  change 3 * (s*s) < Fintype.card (Option (Fin n) → Fin n → ZMod N) at hp
  change 3 * (((recv.card + Fintype.card (InfinitePlace F)) *
    Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c at ht
  rw [← hI] at hc hi hp ht
  exact markedArchSample T C Q label hg hd loci hbad recv c q hq hc hcg hi hp ht
    accept arch good ha hw hheight hB hrecv hother

#print axioms markedArchEventually
end Q484.Mixed
