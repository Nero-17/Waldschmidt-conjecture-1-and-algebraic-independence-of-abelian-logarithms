import JMapSevenN9AcceptedJointOverlap
import Q484.Main.GridSelection

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.Main
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
open Q484.Scales

open Q484.Projection.ProjectiveChart Q484.PositiveSection

open Q484.Projection Q484.AddSection Q484.AddGraph Q484.AddChange


set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192
private theorem n9FilterSubset {α : Type} (p : α → Prop)
    (d e : DecidablePred p) (s : Finset α) :
    @Finset.filter α p d s ⊆ @Finset.filter α p e s := by
  have h : d = e := Subsingleton.elim _ _
  cases h
  exact fun _ ha => ha

-- Q484Recovery112 → N9Selection: specialize at the unchanged hV, label and
-- original witnesses. Discharge the final threshold test separately. This
-- leaves 110 bad.card, 111 counts and both actual rowBound obligations intact.
def n9FixedSelector {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (g s c e₀ height Cinc : ℕ) (H G : ℝ) (q : ℕ)
    (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop) : Prop :=
      0 < q ∧ c ≤ s ∧ 3 * (s.choose (g+1) * (Fintype.card (Option (Fin n))*Cinc)) < N^2 ∧
      3 * (s*s) < Fintype.card (Option (Fin n) → Fin n → ZMod N) ∧
      3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q^c ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ accept w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
        ¬ arch w (x + gridTorsionEmbed (Fin n) N a)).card * q ≤
          Fintype.card (Option (Fin n) → Fin n → ZMod N)) ∧
      (∀ w x, arch w x → rowHeight C Q label x w.embedding ≤ (N:ℝ)^height) ∧
      (∀ w x, accept w x → ∀ (hx : chartKeep C Q label x) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock Q label x j).toMul.left (hx j))‖ ≤
            (p : ℝ)^e₀) ∧
      ∀ {T : Type} [Fintype T] [DecidableEq T],
      ∃ loci : ∀ S : Finset T, Option (Fin n) → Finset (↥S → Fin n → ZMod N),
      (∀ S : Finset T, S.card = g+1 → ∀ a,
        (loci S a).card ≤ Cinc * N ^ (2 * (g + (g+1)*(g-1)))) ∧
      ∀ f ∉ (powersetCard (g+1) (univ : Finset T)).biUnion
        (fun S => incidenceSamples S (productLoci (loci S))), Function.Injective f →
      ∃ (base : FinitePlace F → ℝ) (cost : FinitePlace F → Option (Fin n) → Finset T → ℝ),
        (∀ v, 0 ≤ base v) ∧ (∀ q, coefficientCost q base (fun _ => 0) ≤
          H * (1 + Real.log N)) ∧
        (∀ v j (S : Finset T), S.card = g+1 → 0 ≤ cost v j S) ∧
        (∀ j (S : Finset T), S.card = g+1 → ∀ q : Finset (FinitePlace F),
          ∑ v ∈ q, cost v j S / Module.finrank ℚ F ≤ G) ∧
        ∀ v ∉ receivingPlaces F place, ∀ (x : FullGrid (Fin n) N) (j : Option (Fin n)) (S : Finset T),
          S.card = g+1 → ∃ i ∈ S,
          let y := x + gridTorsionEmbed (Fin n) N (f i)
          ∀ (h : chartKeep C Q label y) t,
            v (sectionValue C.U (C.coord t) (gridBlock Q label y j).toMul.left (h j)) ≤
              Real.exp (base v + cost v j S)

theorem n9AcceptedSelectorThreshold {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (g s c e₀ height Cinc : ℕ) (H G : ℝ) (q : ℕ)
    (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
    (orig : n9FixedSelector (E := E) C Q label place p g s c e₀ height Cinc H G q accept arch)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I)
    (B : ↥(receivingPlaces F place) → Type) [∀ w, Field (B w)] [∀ w, Algebra K (B w)]
    (σ : ∀ w, F →ₐ[K] B w) (b : ↥(receivingPlaces F place) → Fin n → ZMod N) :
    let chart := fun w (y : FullGrid (Fin n) N) => ∀ j,
      n9JointHit f i (n9Projected E (σ w) 0 label (discShear (b w) y) j)
    let tight := fun w y => accept w y ∧ chart w y
    let shift := fun (x : FullGrid (Fin n) N) a => x + gridTorsionEmbed (Fin n) N a
    let reject := fun w x => (univ.filter fun a => ¬ accept w (shift x a)).card
    let lost := fun w x => (univ.filter fun a => accept w (shift x a) ∧ ¬ chart w (shift x a)).card
    let fail := fun w x => (univ.filter fun a => ¬ tight w (shift x a)).card
    let M := Finset.sup univ fun w => Finset.sup univ fun x => reject w x + lost w x
    let total := Fintype.card (Option (Fin n) → Fin n → ZMod N)
    let cap := if M = 0 then q else min q (total / M)
    let lhs := 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
        Fintype.card (FullGrid (Fin n) N)) * s.choose c)
    let budget := fun k : ℕ => ∀ w x, fail w x * k ≤ total
    (∀ w x, fail w x = reject w x + lost w x) ∧
    (∀ k : ℕ, 0 < k → k ≤ q → (budget k ↔ k ≤ cap)) ∧
    ((∃ k : ℕ, 0 < k ∧ k ≤ q ∧ budget k ∧ lhs < k^c) ↔ 0 < cap ∧ lhs < cap^c) ∧
    (¬ (0 < cap ∧ lhs < cap^c) ↔ cap = 0 ∨ cap^c ≤ lhs) ∧
    (0 < cap → lhs < cap^c →
      n9FixedSelector (E := E) C Q label place p g s c e₀ height Cinc H G cap tight arch ∧
      gridSelection (E := E) C Q label place p g s c e₀ height Cinc H G) := by
  intro chart tight shift reject lost fail M total cap lhs budget
  have eqn : ∀ w x, fail w x = reject w x + lost w x := by
    intro w x
    exact (n9AcceptedJointOverlap E (σ w) f i Q label (b w) 0 x (accept w)).2.2.2.2.2.2
  have hsup (r : ℕ) : M ≤ r ↔ ∀ w x, fail w x ≤ r := by
    simp only [M, Finset.sup_le_iff, mem_univ, forall_const, eqn]
  have hc : cap ≤ q := by
    unfold cap
    split
    · exact le_rfl
    · exact min_le_left _ _
  have criterion (k : ℕ) (hk : 0 < k) (hq : k ≤ q) : budget k ↔ k ≤ cap := by
    have aux : budget k ↔ M * k ≤ total := by
      rw [← Nat.le_div_iff_mul_le hk, hsup]
      simp only [budget, Nat.le_div_iff_mul_le hk]
    rw [aux]
    by_cases hm : M = 0
    · simp [cap, hm, hq]
    · rw [show cap = min q (total / M) from if_neg hm, le_min_iff,
          Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm), Nat.mul_comm k M]
      exact ⟨fun h => ⟨hq, h⟩, And.right⟩
  refine ⟨eqn, criterion, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨k, hk, hq, hb, ht⟩
      have h := (criterion k hk hq).mp hb
      exact ⟨hk.trans_le h, ht.trans_le (Nat.pow_le_pow_left h c)⟩
    · rintro ⟨hp, ht⟩
      exact ⟨cap, hp, hc, (criterion cap hp hc).mpr le_rfl, ht⟩
  · omega
  · intro hp ht
    obtain ⟨_, hcs, hi, hs, _, _, ha, hr, hv, hl⟩ := orig
    have fixed : n9FixedSelector (E := E) C Q label place p g s c e₀ height Cinc H G cap tight arch := by
      refine ⟨hp, hcs, hi, hs, ht, ?_,
        fun w x => (Nat.mul_le_mul_left _ hc).trans (ha w x), hr,
        fun w x h => hv w x h.1, hl⟩
      intro w x
      refine le_trans (Nat.mul_le_mul_right cap ?_) ((criterion cap hp hc).mpr le_rfl w x)
      unfold fail
      apply Finset.card_le_card
      apply n9FilterSubset
    exact ⟨fixed, cap, tight, arch, fixed⟩

#print axioms n9AcceptedSelectorThreshold
end Q484.Main
