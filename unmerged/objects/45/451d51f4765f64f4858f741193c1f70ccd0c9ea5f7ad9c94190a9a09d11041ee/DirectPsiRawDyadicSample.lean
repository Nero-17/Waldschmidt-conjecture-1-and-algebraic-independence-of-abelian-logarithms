import Q484.SignedFull.DirectPsiRawJetSample
import Q484.SignedFull.DirectPsiRawBudgetScale
import Q484.HeightFull.ChosenPsiDyadicMass
import Q484.HeightFull.ChosenPsiFamilyIdeal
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

theorem psiRawDyadicSample (V : Type) [Fintype V] {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+a+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S : Type} [Fintype S],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (p : S → MvPolynomial V F)
    (raw : (Fin d → ZMod N) → V → (Fin d → ℕ) → F) (M : ℝ)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ y i, JetClears (D y) (D y) 1 J (raw y i))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v →
      emultiplicity v.maximalIdeal.asIdeal (D y) ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (bits E : ℕ) (δ K G : ℝ) (A B : (Fin d → ZMod N) → InfinitePlace F → ℝ) (A' B' : InfinitePlace F → ℝ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hK : 1 ≤ K)
    (ρ : F →+* ℂ) (ii : F) (hi : ρ ii = Complex.I)
    (hpoly : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG : 0 ≤ G) (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp G)
    (hE : (E:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val → ∀ i k,
      ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (raw y i k)‖ *
        δ^(∑ j, k j) ≤ K)
    (hk : K ≤ Real.exp M) (hiδ : 1/δ ≤ Real.exp M)
    (hm : M ≤ R^a)
    (hA : ∀ y v, 0 ≤ A y v) (hB : ∀ y v, 0 ≤ B y v)
    (hA' : ∀ v, 0 ≤ A' v) (hB' : ∀ v, 0 ≤ B' v)
    (hall : ∀ (v : InfinitePlace F) y i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A y v + B y v * (∑ t,j t : ℕ)))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ i j, (∑ t,j t) ≤ J →
      ‖v.embedding (raw y i j)‖ ≤ Real.exp (A' v + B' v * (∑ t,j t : ℕ)))
    (hd : ∀ y, normalizedLogNorm (D y) ≤ R^a)
    (hl₀ : normalizedLogNorm L ≤ R^a)
    (hrange : ∀ y, coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (B y) + ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (hwide : ∀ v, A' v+B' v+((d:ℝ)+1)*Real.log 2 ≤ R^a)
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

  obtain ⟨c,hc,ev⟩ := psiRawJetSample q place scale e eF (b+a) BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [ev,scale.m_top.eventually (psiRawBudgetScale b a),
    scale.m_top.eventually (chosenPsiDyadicMass V b),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hnum hs mass hr'
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p raw M bad bad' D L hD hL hclear hord
    bits E δ K G A B A' B' hδ hδ₁ hK ρ ii hi hpoly hG hcoeff hE hJ hsize hdeg hrec hk hiδ hm
    hA hB hA' hB' hall hgood hd hl₀ hrange hwide ha hb loci hl ho
  obtain ⟨hHY,hbits,hfac,haux⟩ := hs E J bits G hG hE hJ hsize
  have hR : 1 ≤ R := hr'
  have hY : 0 ≤ Y := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (zero_le_one.trans hR) _)
  refine hnum (F:=F) hfield J p raw M bad bad' D L hD hL hclear hord
    bits E δ K ((m:ℝ)*R^(b+10)) A B A' B' hδ hδ₁ hK (psiFamily_dyadic_clear ρ ii hi bits p hpoly)
    hdeg hrec hk hiδ ((haux M hm).trans ?_) hA hB hA' hB'
    (fun v u => mass (p u) (hdeg u) (fun ψ => hcoeff ψ u) hE hsize v.embedding)
    hall hgood (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (zero_le_one.trans hR) _))
    hHY hbits hfac (fun y => haux _ (hd y)) (haux _ hl₀) (fun y => haux _ (hrange y))
    (fun v => haux _ (hwide v)) ha hb loci hl ho
  change Y/16 ≤ Y/4
  linarith
#print axioms psiRawDyadicSample
end Q484.Signed.Direct
