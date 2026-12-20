import Q484.SignedFull.DirectPsiRawSampleScale
import Q484.SignedFull.DirectPsiRowFieldSize
import Q484.SignedFull.DirectPsiRawJetRows
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

theorem psiRawJetSample {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S V : Type} [Fintype S],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (p : S → MvPolynomial V F)
    (raw : (Fin d → ZMod N) → V → (Fin d → ℕ) → F) (M : ℝ)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ y i, JetClears (D y) (D y) 1 J (raw y i))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v →
      emultiplicity v.maximalIdeal.asIdeal (D y) ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (bits E : ℕ) (δ K H : ℝ) (A B : (Fin d → ZMod N) → InfinitePlace F → ℝ) (A' B' : InfinitePlace F → ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 1 ≤ K)
    (hpoly : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val → ∀ i k,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (raw y i k)‖ *
        δ^(∑ j, k j) ≤ K)
    (hk : K ≤ Real.exp M) (hiδ : 1/δ ≤ Real.exp M)
    (hm : ((E:ℝ)+J)*M ≤ Y/4)
    (hA : ∀ y v, 0 ≤ A y v) (hB : ∀ y v, 0 ≤ B y v)
    (hA' : ∀ v, 0 ≤ A' v) (hB' : ∀ v, 0 ≤ B' v)
    (hmass : ∀ (v : InfinitePlace F) u, simplexMass (MvPolynomial.map v.embedding (p u)) ≤ Real.exp H)
    (hall : ∀ (v : InfinitePlace F) y i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A y v + B y v * (∑ t,j t : ℕ)))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A' v + B' v * (∑ t,j t : ℕ)))
    (hH : 0 ≤ H) (hHY : H ≤ Y/16)
    (hbits₀ : (bits:ℝ) ≤ Y/32) (hfac : Real.log (J.factorial:ℝ) ≤ Y/32)
    (hd : ∀ y, ((E:ℝ)+J)*normalizedLogNorm (D y) ≤ Y/16)
    (hl₀ : ((E:ℝ)+J)*normalizedLogNorm L ≤ Y/16)
    (hrange : ∀ y, ((E:ℝ)+J)*(coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (B y) + ((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (hwide : ∀ v, ((E:ℝ)+J)*(A' v+B' v+((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (ha : ∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (loci : FinitePlace F → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N))
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j),
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u) (raw y) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  obtain ⟨c,hc,ev⟩ := psiRawSampleScale (I:=I) scale place d eF BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [ev,scale.m_top.eventually psiRowScale,
    psiRowFieldSize scale eF BF (le_refl 0)] with i hnum hs hfieldSize
  intro m N R Y q₁ _ F _ _ _ _ hfield S V _ recv J p raw M bad bad' D L hD hL hclear hord
    bits E δ K H A B A' B' hδ hδ₁ hK hpoly hdeg hrec hk hiδ hm hA hB hA' hB' hmass hall hgood
    hH hHY hbits₀ hfac hd hl₀ hrange hwide ha hb loci hl ho
  obtain ⟨hq,hcn,hj,hi,hp,ht⟩ := hnum (F:=F) hfield
  obtain ⟨h200,_,hR⟩ := hs r hr
  have hmY : (m:ℝ) ≤ Y := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (one_le_pow₀ (one_le_two.trans hR))
  have hf : ballThreshold F / Real.log 2 ≤ (m:ℝ) := by
    simpa only [precision,mul_zero,Real.rpow_zero,mul_one] using (hfieldSize F hfield).1
  exact psiRawJetRows q place e J p raw R c Y M bad bad' D L hD hL hclear hord
    bits E δ K H A B A' B' hδ hδ₁ hK hpoly hdeg hrec hk hiδ hm hA hB hA' hB' hmass hall hgood
    hH hHY hR (h200.trans hmY) (hf.trans hmY) hbits₀ hfac hd hl₀ hrange hwide
    recv q₁ hq hcn hj hi hp ht ha hb loci hl ho

#print axioms psiRawJetSample
end Q484.Signed.Direct
