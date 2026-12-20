import Q484.SignedFull.DirectPsiOrbitDenFlow
import Q484.SignedFull.DirectPsiRawManyFieldCost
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
theorem psiRawManyFlowMaskedPriced {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
    (axis : Sigma L₀ ≃ PairIndex I) {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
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
    ∀ (J : ℕ) (p : S → MvPolynomial (Unit × P L₀) F)
      (n : ℕ) (g₂ : PsiAxis I → F) (c₀ t : I → F) (row col : PairIndex I → I)
      (x : (Fin d → ZMod N) → ChosenGenerator I (PairIndex I) → F)
      (u : (Fin d → ZMod N) → I → Fin 3 → F)
      (τ : (Fin d → ZMod N) → PairIndex I → Bool → F) (ok : (Fin d → ZMod N) → Prop),
    let pt := fun y => if ok y then rawPsiPoint (x y) c₀ row col (u y) (τ y) else 0
    ∀ (M U H : ℝ) (hH : 1 ≤ H) (hU : 0 ≤ U)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L Z : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥) (hZ : Z ≠ ⊥)
    (hclear : ∀ y j, IdealClears (D y) (pt y j))
    (h2 : IdealClears Z (2:F)⁻¹) (hg : ∀ a, IdealClears Z (g₂ a/2))
    (ht : ∀ i, IdealClears Z (t i))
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
      ‖σ (2:F)⁻¹‖ ≤ H ∧ (∀ a, ‖σ (g₂ a/2)‖ ≤ H) ∧ (∀ i, ‖σ (t i)‖ ≤ H) ∧
      (∀ j, ‖σ (pt y j)‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : Real.log (8+H+H^2) + 3*U + Real.log q ≤ M)
    (hm : M ≤ R^a)
    (hA : ∀ y v, 0 ≤ A y v) (hA' : ∀ v, 0 ≤ A' v)
    (harch : ∀ v : InfinitePlace F,
      (∀ a, ‖v.embedding (g₂ a/2)‖ ≤ H) ∧ (∀ i, ‖v.embedding (t i)‖ ≤ H))
    (hall : ∀ (v : InfinitePlace F) y j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A y v))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A' v))
    (hd : ∀ y, 2*normalizedLogNorm Z + 4*normalizedLogNorm (D y) ≤ R^a)
    (hl₀ : 2*normalizedLogNorm Z + 4*normalizedLogNorm L ≤ R^a)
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
    jetRowCosts q place J (fun s y k (_ : Unit) => if ok y then letterCoeff (p s) (rawPsiManyCoord (x y) n g₂ c₀ t row col e (u y) (τ y) axis) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  obtain ⟨c,hc,hev⟩ := psiRawManyFlowMasked q place axis scale e eF b a BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [hev] with i hi
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p n g₂ c₀ t row col x u τ ok pt
    M U H hH hU bad bad' D L Z hD hL hZ hclear h2 hg ht hord bits E G₀ A A' ρ ii hii hdyadic
    hG₀ hcoeff hE hJ hsize hdeg hrec hk hiδ hm hA hA' harch hall hgood hd hl₀ hrange hwide ha hb loci hl ho
  letI := Fintype.ofEquiv (Fin d) e
  have h0 : 0 ≤ H := zero_le_one.trans hH
  have hprice : Z^2 ≠ ⊥ ∧ normalizedLogNorm (Z^2) = 2*normalizedLogNorm Z := by
    have h := psiRawPrice Z Z 1 hZ hZ
    rw [pow_two]
    simpa only [pow_one,Nat.cast_one,one_mul,two_mul] using h
  refine hi (F:=F) hfield J p n g₂ c₀ t row col x u τ ok 3
    (rawPsiManyField_deg n g₂ t row col e) M (Real.log (8+H+H^2)) U ((8+H+H^2)*((n:ℝ)+1))
    (Real.log_nonneg (by linarith [sq_nonneg H])) hU (by positivity)
    bad bad' D L (Z^2) hD hL hprice.1 hclear
    (fun i j => rawPsiManyField_clear n g₂ t row col e h2 hg ht i j) hord
    bits E G₀ A A' ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg ?_ hk
    (by simpa using hiδ) hm hA hA'
    (fun v => rawPsiManyField_mass n g₂ t row col e v.embedding hH (harch v).1 (harch v).2)
    hall hgood ?_ ?_ hrange hwide ha hb loci hl ho
  · intro v y hy
    obtain ⟨h₂,hg',ht',hx⟩ := hrec v y hy
    refine ⟨?_,hx⟩
    rw [Real.exp_log (by positivity : 0 < 8+H+H^2)]
    exact rawPsiManyField_recv n g₂ t row col e
      (algebraMap F (receiveField F q place ((receivingIndex F place).symm v))) hH h₂ hg' ht'
  · intro y
    norm_num [hprice.2]
    exact hd y
  · norm_num [hprice.2]
    exact hl₀
#print axioms psiRawManyFlowMaskedPriced
end Q484.Signed.Direct

