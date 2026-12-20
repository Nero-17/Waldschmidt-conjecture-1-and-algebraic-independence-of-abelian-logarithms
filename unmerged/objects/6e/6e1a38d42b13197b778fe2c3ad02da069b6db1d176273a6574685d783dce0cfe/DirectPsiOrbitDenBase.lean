import Q484.SignedFull.DirectPsiRawBase
import Q484.SignedFull.DirectPsiOrbitDenPriced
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

open Q484.Height.MarkedProjection Q484.CrystalFull
theorem psiRawManyFlowMaskedBase {B : Type} [Field B] [NumberField B] (g₂ : PsiAxis I → B) (t : I → B) {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
    (axis : Sigma L₀ ≃ PairIndex I) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    (e : Fin d ≃ Col I (PairIndex I)) (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ := 0) :
    ∃ H : ℝ, 1 ≤ H ∧ ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1)+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
      {S : Type} [Fintype S],
    let recv := receivingPlaces F place
    ∀ (J : ℕ) (p : S → MvPolynomial (Unit × P L₀) F)
      (n : ℕ) (j₀ : B →+* F) (c₀ : I → F) (row col : PairIndex I → I)
      (x : (Fin d → ZMod N) → ChosenGenerator I (PairIndex I) → F)
      (u : (Fin d → ZMod N) → I → Fin 3 → F)
      (τ : (Fin d → ZMod N) → PairIndex I → Bool → F) (ok : (Fin d → ZMod N) → Prop),
    let pt := fun y => if ok y then rawPsiPoint (x y) c₀ row col (u y) (τ y) else 0
    ∀ (M U : ℝ) (hU : 0 ≤ U)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥)
    (hclear : ∀ y j, IdealClears (D y) (pt y j))
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v →
      emultiplicity v.maximalIdeal.asIdeal (D y) ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (bits E : ℕ) (G₀ : ℝ) (A : (Fin d → ZMod N) → InfinitePlace F → ℝ) (A' : InfinitePlace F → ℝ)
    (ρ : F →+* ℂ) (ii : F) (hii : ρ ii = Complex.I)
    (hdyadic : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F)+(y:F)*ii)
    (hG₀ : 0 ≤ G₀) (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp G₀)
    (hE : (E:ℝ) ≤ (m:ℝ)*R^(b+7)) (hJ : (J:ℝ) ≤ (m:ℝ)*R^(b+7))
    (hsize : G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ j, ‖σ (pt y j)‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : Real.log (8+H+H^2) + 3*U + Real.log q ≤ M)
    (hm : M ≤ R^a)
    (hA : ∀ y v, 0 ≤ A y v) (hA' : ∀ v, 0 ≤ A' v)
    (hall : ∀ (v : InfinitePlace F) y j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A y v))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A' v))
    (hd : ∀ y, normalizedLogNorm (D y) ≤ R^a)
    (hl₀ : normalizedLogNorm L ≤ R^a)
    (hrange : ∀ y, coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (fun v => psiRawSlope d (Fintype.card (PsiGenerator I (PairIndex I))) 3 ((8+H+H^2)*((n:ℝ)+1)) (A y v)) +
      ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (hwide : ∀ v, A' v+psiRawSlope d (Fintype.card (PsiGenerator I (PairIndex I))) 3 ((8+H+H^2)*((n:ℝ)+1)) (A' v)+
      ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (ha : ∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (loci : FinitePlace F → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N))
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j),
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiManyCoord (x y) n (j₀ ∘ g₂) c₀ (j₀ ∘ t) row col e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  obtain ⟨z,hz,H,hH,hbase⟩ := rawPsiBase g₂ t q
  obtain ⟨c,hc,hev⟩ := psiRawManyFlowMaskedPriced q place axis scale e eF b (a+1) BF hr hε hε' extra
  refine ⟨H,hH,c,hc,?_⟩
  filter_upwards [hev,(smooth_top.comp scale.m_top).eventually
    (eventually_ge_atTop (max (1:ℝ) (2*Real.log z+4)))] with i hi hR
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p n j₀ c₀ row col x u τ ok pt
    M U hU bad bad' D L hD hL hclear hord bits E G₀ A A' ρ ii hii hdyadic
    hG₀ hcoeff hE hJ hsize hdeg hrec hk hiδ hm hA hA' hall hgood hd hl₀ hrange hwide ha hb loci hl ho
  obtain ⟨⟨h2,hg,ht⟩,harch,hrecv⟩ := hbase j₀
  have hR' : max (1:ℝ) (2*Real.log z+4) ≤ R := hR
  have hr1 := (le_max_left _ _).trans hR'
  have hpow : R^a ≤ R^(a+1) := pow_le_pow_right₀ hr1 (Nat.le_succ a)
  have hprice (D : Ideal (𝓞 F)) (h : normalizedLogNorm D ≤ R^a) :
      2*normalizedLogNorm (Ideal.span {(z:𝓞 F)}) + 4*normalizedLogNorm D ≤ R^(a+1) := by
    rw [normalizedLogNorm_natCast,pow_succ]
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ z by exact_mod_cast hz)
    have h1 : 1 ≤ R^a := one_le_pow₀ hr1
    have h2' := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR') (zero_le_one.trans h1)
    nlinarith [mul_nonneg hlog (sub_nonneg.mpr h1)]
  refine hi (F:=F) hfield J p n (j₀ ∘ g₂) c₀ (j₀ ∘ t) row col x u τ ok
    M U H hH hU bad bad' D L (Ideal.span {(z:𝓞 F)}) hD hL
    (by rw [Ne,Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hz.ne')
    hclear h2 hg ht hord bits E G₀ A A' ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg ?_
    hk hiδ (hm.trans hpow) hA hA' (fun v => (harch v.embedding).2) hall hgood
    (fun y => hprice _ (hd y)) (hprice _ hl₀) (fun y => (hrange y).trans hpow)
    (fun v => (hwide v).trans hpow) ha hb loci hl ho
  intro v y hy
  obtain ⟨h₂,hg',ht'⟩ := hrecv (algebraMap F (receiveField F q place ((receivingIndex F place).symm v)))
  exact ⟨h₂,hg',ht',hrec v y hy⟩
#print axioms psiRawManyFlowMaskedBase
end Q484.Signed.Direct

