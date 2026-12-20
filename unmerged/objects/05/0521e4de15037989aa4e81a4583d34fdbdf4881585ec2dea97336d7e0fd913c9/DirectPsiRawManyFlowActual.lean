import Q484.SignedFull.DirectPsiRawFlowDyadic
import Q484.SignedFull.DirectPsiRawManyEndpoint
import Q484.SignedFull.DirectPsiRawFlowCoord
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid MvPolynomial Q484.Readout Q484.Height.MarkedProjection
set_option maxHeartbeats 2000000
variable {I J F : Type} [Field F] [NumberField F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (n : ℕ) (g₂ : PsiAxis I → F) (c t : I → F)
    (row col : J → I) (e : Fin d ≃ Col I J)
    (u : I → Fin 3 → F) (ρ : J → Bool → F)
    [Fintype I] {L : PsiAxis I → Type} (axis : Sigma L ≃ J)

theorem rawPsiManyCoord_flow (j : Unit × P L) :
    rawPsiManyCoord x n g₂ c t row col e u ρ axis j =
    algebraicJet (fun i => hjetField (rawPsiManyField n g₂ t row col e) i)
      (eval (rawPsiPoint x c row col u ρ)) ((psiChartVar axis j).elim 1 X) := by
  funext k
  unfold rawPsiManyCoord psiChartPoly
  rw [aeval_X]
  have h (W : Fin d → PsiGenerator I J → MvPolynomial (PsiGenerator I J) F) :
      (fun i => ⇑(hjetField W i)) = (fun i p => ∑ b, W i b * pderiv b p) := by
    funext i p
    exact hjetField_apply W i p
  rw [h]

#print axioms rawPsiManyCoord_flow
end Q484.Signed.Direct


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
theorem psiRawManyFlowActual {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)]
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
      (τ : (Fin d → ZMod N) → PairIndex I → Bool → F),
    let W := rawPsiManyField n g₂ t row col e
    let pt := fun y => rawPsiPoint (x y) c₀ row col (u y) (τ y)
    ∀ (w : ℕ) (hwdeg : ∀ i j, (W i j).totalDegree ≤ w)
    (M G U C : ℝ) (hG : 0 ≤ G) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L Z : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥) (hZ : Z ≠ ⊥)
    (hclear : ∀ y j, IdealClears (D y) (pt y j))
    (hW : ∀ i j m, IdealClears Z ((W i j).coeff m))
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
      (∀ i j m, ‖σ ((W i j).coeff m)‖ ≤ Real.exp G) ∧
      (∀ j, ‖σ (pt y j)‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : G + w*U + Real.log q ≤ M)
    (hm : M ≤ R^a)
    (hA : ∀ y v, 0 ≤ A y v) (hA' : ∀ v, 0 ≤ A' v)
    (hfieldMass : ∀ (v : InfinitePlace F) i j,
      simplexMass (MvPolynomial.map v.embedding (W i j)) ≤ C)
    (hall : ∀ (v : InfinitePlace F) y j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A y v))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A' v))
    (hd : ∀ y, normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm (D y) ≤ R^a)
    (hl₀ : normalizedLogNorm Z + ((w:ℝ)+1)*normalizedLogNorm L ≤ R^a)
    (hrange : ∀ y, coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (fun v => psiRawSlope d (Fintype.card (PsiGenerator I (PairIndex I))) w C (A y v)) +
      ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (hwide : ∀ v, A' v+psiRawSlope d (Fintype.card (PsiGenerator I (PairIndex I))) w C (A' v)+
      ((d:ℝ)+1)*Real.log 2 ≤ R^a)
    (ha : ∀ w x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (hb : ∀ w ∈ recv, ∀ x, (univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N) => x + orbitShiftRow e a ∈ bad w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod N × ZMod N)))
    (loci : FinitePlace F → (Fin d → ZMod N) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod N × ZMod N))
    (hl : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ bad l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j),
    jetRowCosts q place J (fun s y k (_ : Unit) => letterCoeff (p s) (rawPsiManyCoord (x y) n g₂ c₀ t row col e (u y) (τ y) axis) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by

  obtain ⟨c,hc,hev⟩ := psiRawFlowDyadic q place (Unit × P L₀) scale e eF b a BF hr hε hε' extra
  refine ⟨c,hc,?_⟩
  filter_upwards [hev] with i hi
  intro m N R Y q₁ _ F _ _ _ _ hfield S _ recv J p n g₂ c₀ t row col x u τ W pt w hwdeg
    M G U C hG hU hC bad bad' D L Z hD hL hZ hclear hW hord bits E G₀ A A' ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg hrec
    hk hiδ hm hA hA' hfieldMass hall hgood hd hl₀ hrange hwide ha hb loci hl ho
  have hcoord (y : Fin d → ZMod N) :
      rawPsiManyCoord (x y) n g₂ c₀ t row col e (u y) (τ y) axis =
      fun j => algebraicJet (fun i => hjetField W i) (MvPolynomial.eval (pt y))
        ((psiChartVar axis j).elim 1 MvPolynomial.X) := by
    letI := Fintype.ofEquiv (Fin d) e
    funext j
    exact rawPsiManyCoord_flow (x y) n g₂ c₀ t row col e (u y) (τ y) axis j
  simp only [hcoord]
  refine hi (F:=F) (K:=F) hfield J p (psiChartVar axis) MvPolynomial.X
    (hjetField W) W (psiRawFlow_X W) (fun y => MvPolynomial.eval (pt y))
    (by intro y z; simp) w hwdeg M G U C hG hU hC bad bad' D L Z hD hL hZ
    ?_ hW hord bits E G₀ A A' ρ ii hii hdyadic hG₀ hcoeff hE hJ hsize hdeg ?_
    hk hiδ hm hA hA' ?_ ?_ ?_ hd hl₀ hrange hwide ha hb loci hl ho
  · simpa using hclear
  · simpa using hrec
  · exact hfieldMass
  · simpa using hall
  · simpa using hgood
#print axioms psiRawManyFlowActual
end Q484.Signed.Direct

