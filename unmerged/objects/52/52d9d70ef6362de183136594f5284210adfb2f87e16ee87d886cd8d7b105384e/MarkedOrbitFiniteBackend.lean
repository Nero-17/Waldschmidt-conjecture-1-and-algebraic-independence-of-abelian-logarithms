import Q484.HeightFull.MarkedOrbitFiniteCombine
import Q484.HeightFull.OrbitShiftAway
namespace Q484.HeightFull
open Q484.Height Q484.Crystal Q484.Height.MarkedProjection Real WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2400000
variable {L I : Type} [Field L] [NumberField L] {K : I → Type}
  [LinearOrder I] [Fintype I] [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
open NumberField Q484.Local Q484.Height.MarkedUnit
open IsDedekindDomain Q484.Division
theorem markedOrbitFiniteBackend (g₂ g₃ : L) (u t : ∀ i, Labels K i → L) :
    ∃ (M₀ : ℕ) (P : ℝ), 0 < M₀ ∧ 0 ≤ P ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      {N d : ℕ} [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
      {Z E : Type} [AddCommGroup Z] [AddCommGroup E] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
      (β : killedBy N E ≃+ ZMod N × ZMod N)
      (base : Z →+ (I → E)) (mark : ∀ i, K i → E)
      (aff : E →+ Point ((markedShort g₂ g₃).baseChange F))
      (vec : ZMod N → Z → (Bool → Fin 2 → E) → Idx → F)
      (tor : ZMod N → Z → (Bool → Fin 2 → E) → ∀ i, Labels K i → F)
      (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
      (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
      (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
      (inj : Function.Injective aff) (aux : ∀ i, K i → Fin 3 → E)
      (M : ℕ) (hM : 0 < M)
      (b d₀ : FinitePlace F → ℝ) (B D : ℝ)
      (hb : ∀ v, 0 ≤ b v) (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ B)
      (hd : ∀ v, 0 ≤ d₀ v) (cd : ∀ s, coefficientCost s d₀ (fun _ => 0) ≤ D)
      {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
      (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(q : ℤ)})] {Cp : Type} [NormedField Cp]
      (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
      (hs : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F q place v) z‖)
      (inside : FinitePlace F → Finset (Fin d → ZMod N)) (pure : Finset (Fin d → ZMod N))
      (q₁ c : ℕ) (R : ℝ) (hR : 0 ≤ R),
    let recv := receivingPlaces F place
    let count := fun bad : FinitePlace F → Finset (Fin d → ZMod N) =>
      ∀ w ∈ recv, ∀ x, (Finset.univ.filter fun a : Idx → (ZMod N × ZMod N) =>
        x + orbitShiftRow idx a ∈ bad w).card * q₁ ≤ Fintype.card (Idx → (ZMod N × ZMod N))
    count inside →
    (∃ bad : FinitePlace F → Finset (Fin d → ZMod N),
      ∃ loci : FinitePlace F → (Fin d → ZMod N) → Idx → Finset (ZMod N × ZMod N),
      (∀ l ∈ recv, bad l = inside l) ∧
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (idx.symm .scalar) = 0 → (∀ j, y (idx.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair idx j (x+y) ∈ loci l x j) ∧
      ∀ l ∉ recv, ∀ z ∉ bad l,
      let H := exp (2 * log ((l ((M*N:ℕ):F))⁻¹))
      (∀ j, let P := orbitShiftActual idx Q basis β base (AddMonoidHom.id E) z j
            P ≠ 0 ∧ l (markedX (aff P)) ≤ H) ∧
      ∀ i k, ∀ w ∈ slopeWindow (mark i k) (aux i k),
        let P := base (orbitMarkedPoint Q basis (z ∘ idx.symm)) i + w
        P ≠ 0 ∧ l (markedX (aff P)) ≤ H) →
    let l := fun v : FinitePlace F => log ((v ((M*N:ℕ):F))⁻¹)
    let row := fun y => hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
    let pts := fun y => combined (base (row y).2.1) (row y).2.2
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    let pt := orbitProjectiveGrid Q basis β idx 1 (projection base mark coords)
    let x := fun y => ratio (pt (Multiplicative.ofAdd y))
    let hrx := fun bad : FinitePlace F → Finset (Fin d → ZMod N) =>
      ∀ v y, y ∉ bad (placeIndex F place v) → y ∉ pure → ∀ i, ‖embedP v (x y i)‖ ≤ exp R
    hrx inside →
    (∀ (v : FinitePlace F) y, Good (pts y) (marks mark) →
      (∀ i, v (markedX (aff (pts y i))) ≤ exp (2*l v)) →
      ∀ i, v (vec (row y).1 (row y).2.1 (row y).2.2 i) ≤ exp (b v)) →
    (∀ (v : FinitePlace F) y, Good (pts y) (marks mark) →
      (∀ i k, ∀ w ∈ slopeWindow (mark i k) (aux i k), base (row y).2.1 i+w ≠ 0 →
        v (markedX (aff (base (row y).2.1 i+w))) ≤ exp (2*l v)) →
      ∀ i j, let z := tor (row y).1 (row y).2.1 (row y).2.2 i j
             log (max 1 (max (v z) (v (z⁻¹)))) ≤ 66*d₀ v + 14*l v) →
    ∃ bad : FinitePlace F → Finset (Fin d → ZMod N),
      ∃ loci : FinitePlace F → (Fin d → ZMod N) → Idx → Finset (ZMod N × ZMod N),
      count bad ∧
      (∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c) ∧
      (∀ l ∉ recv, ∀ x y, y (idx.symm .scalar) = 0 → (∀ j, y (idx.symm (.center j)) = 0) →
        x+y ∈ bad l → ∃ j, orbitShiftPair idx j (x+y) ∈ loci l x j) ∧ hrx bad ∧
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ R+B+4*(log M₀+2*log (M*N:ℕ))+P+66*D+15*log (M*N:ℕ)) ∧
      ∀ v y, y ∉ bad v → y ∉ pure → ∀ i, v (x y i) ≤ exp (g v) := by
  obtain ⟨M₀,P,hM₀,hP,comb⟩ := markedOrbitFiniteCombine g₂ g₃ u t
  refine ⟨M₀,P,hM₀,hP,?_⟩
  intro F _ _ _ N d _ idx Z E _ _ Q basis β base mark aff vec tor hn hu ht inj aux M hM b d₀ B D hb cb hd cd Base _ _ _ q _ place _ _ Cp _ embedP hs inside pure q₁ c R hR recv count hbrecv away l row pts coords pt x hrx hrx₀ vecB torB
  obtain ⟨bad,loci,eq,hloc,ho,win⟩ := away
  have hx : hrx bad := by
    intro v
    rw [eq _ (Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩)]
    exact hrx₀ v
  refine ⟨bad,loci,?_,hloc,ho,hx,?_⟩
  · intro w hw
    rw [eq w hw]
    exact hbrecv w hw
  obtain ⟨r,hr,cr,hrecv⟩ := markedReceivingCost q place embedP hs x bad pure hR hx
  refine comb F idx Q basis β base mark aff vec tor hn hu ht inj aux M hM recv bad pure
    b d₀ r B D R hb cb hd cd hr cr hrecv ?_ vecB ?_
  · intro v hv y hy _
    obtain ⟨a,w⟩ := win v hv y hy
    refine ⟨?_,w⟩
    rintro (i | ⟨s,k⟩)
    · exact a (.inl i)
    · exact a (.inr (s,k))
  · intro v hv y hy _ good
    exact torB v y good (fun i k w hw _ => ((win v hv y hy).2 i k w hw).2)

#print axioms markedOrbitFiniteBackend
end Q484.HeightFull
