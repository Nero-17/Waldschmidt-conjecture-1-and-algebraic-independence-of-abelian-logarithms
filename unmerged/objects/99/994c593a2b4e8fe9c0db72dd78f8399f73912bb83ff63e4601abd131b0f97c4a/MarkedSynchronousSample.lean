import Q484.MixedFull.MixedHeightSample
import Q484.Local.SynchronousSample

namespace Q484.Mixed
open Q484.Local Q484.Division Q484.Readout Finset
open scoped Classical Fin.CommRing
noncomputable section
set_option maxHeartbeats 5000000

variable {n N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
local notation "G" => FullGrid (Fin n) N
local notation "Y" => FullGrid (Fin n ⊕ T) N

def markedBad (ok : Bool → G → Prop) : Finset Y :=
  univ.filter fun x => ∃ a : Option T, ¬ ok a.isSome (mixedHeightProj a x)

theorem markedSample (ok : Bool → G → Prop) (sample : Finset G)
    {c : ℕ} (hs : ∀ b z, (sample.filter fun y => z+y ∈ (univ.filter fun i => ¬ ok b i)).card ≤ c)
    (x : Y) :
    ((sample.map (mixedHeightLift T)).filter fun y => x+y ∈ markedBad ok).card ≤
      (Fintype.card T+1)*c := by
  let pieces := fun a : Option T =>
    sample.filter fun y => mixedHeightProj a x + y ∈ (univ.filter fun i => ¬ ok a.isSome i)
  rw [filter_map,card_map]
  refine le_trans (b := (univ.biUnion pieces).card) (card_le_card ?_) ?_
  · intro y hy
    obtain ⟨h,hbad⟩ := mem_filter.mp hy
    obtain ⟨a,ha⟩ := (mem_filter.mp hbad).2
    rw [mixedHeightProj_add, mixedHeightProj_lift] at ha
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,ha⟩⟩⟩
  · refine card_biUnion_le.trans ((sum_le_sum (fun a _ => hs a.isSome (mixedHeightProj a x))).trans ?_)
    simp [Fintype.card_option]

variable {I L W : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Fintype W]
local notation "J" => Option (Fin n)
local notation "A" => Fin n → ZMod N

theorem markedSynchronousSample (T : Type) [Fintype T] [DecidableEq T]
    {g C : ℕ} (hg : 0 < g) (hd : n = 2*g)
    (loci : ∀ K : Finset I, J → Finset (↥K → A))
    (hbad : ∀ K : Finset I, K.card = g+1 → ∀ j,
      (loci K j).card ≤ C * N ^ (2 * (g + (g+1)*(g-1))))
    (recv : Finset (Bool × L)) (c q : ℕ)
    (hq : 0 < q) (hc : c ≤ Fintype.card I) (hcg : Fintype.card J * g ≤ c)
    (hi : 3 * ((Fintype.card I).choose (g+1) * (Fintype.card J * C)) < N^2)
    (hp : 3 * (Fintype.card I * Fintype.card I) < Fintype.card (J → A))
    (ht : 3 * (((recv.card + Fintype.card (Bool × W)) * Fintype.card G) *
      (Fintype.card I).choose c) < q^c)
    (accept : ↥recv → G → Prop) (arch : Bool × W → G → Prop)
    (good : (I → J → A) → Bool × L → G → Prop) :
    let embed := gridTorsionEmbed (Fin n) N
    let incidence := (powersetCard (g+1) (univ : Finset I)).biUnion
      (fun K => incidenceSamples K (productLoci (loci K)))
    (∀ v x, (univ.filter fun a : J → A => ¬ accept v (x + embed a)).card * q ≤
      Fintype.card (J → A)) →
    (∀ w x, (univ.filter fun a : J → A => ¬ arch w (x + embed a)).card * q ≤
      Fintype.card (J → A)) →
    (∀ f ∉ incidence, Function.Injective f → ∀ (v : ↥recv) x, accept v x → good f v.val x) →
    (∀ f ∉ incidence, Function.Injective f → ∀ l ∉ recv, ∀ x,
      (univ.filter fun i => ¬ good f l (x + embed (f i))).card ≤ Fintype.card J * g) →
    ∃ (f : I → J → A) (S : Finset (FullGrid (Fin n ⊕ T) N)), f ∉ incidence ∧ Function.Injective f ∧
      S.Nonempty ∧ S.card = Fintype.card I ∧
      (∀ l x, (S.filter fun y => x+y ∈ markedBad (fun t => good f (t,l))).card ≤
        (Fintype.card T+1)*c) ∧
      (∀ w x, (S.filter fun y => x+y ∈ markedBad (fun t => arch (t,w))).card ≤
        (Fintype.card T+1)*c) := by
  intro embed incidence ha hw hrecv hother
  have hA : Fintype.card A = N^(2*g) := by rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,hd]
  obtain ⟨f,S,hfi,hinj,_,hs,hcard,hf,ha'⟩ :=
    synchronousSample (NeZero.pos N) hg hA embed loci hbad recv c q hq hc hcg hi hp ht
      accept arch good ha hw hrecv hother
  refine ⟨f,S.map (mixedHeightLift T),hfi,hinj,hs.map _,by rw [card_map,hcard],?_,?_⟩
  · exact fun l => markedSample _ _ (fun b => hf (b,l))
  · exact fun w => markedSample _ _ (fun b => ha' (b,w))

#print axioms markedSynchronousSample
end
end Q484.Mixed

