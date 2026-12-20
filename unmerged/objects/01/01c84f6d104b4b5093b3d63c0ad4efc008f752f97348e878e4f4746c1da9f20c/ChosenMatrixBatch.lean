import Q484.HeightFull.ChosenMatrix
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)


set_option maxHeartbeats 6000000 in
def matrixResidual {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    [DecidablePred (pairedProlongation (F := F) L)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p]) (t d cut jetDegree q : ℕ)
    (A : Matrix X Y F) (mult : F) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius η tolerance gain rad br cr dr : ℝ) (modulus : ℂ) (hmodulus : modulus ≠ 0)
    (hu₁ : U.det ≠ 0)
    (P : Ideal (𝓞 F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F) : Prop :=
    ∀ (hnear : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) *
      ((Fintype.card (Col I J) : ℝ)^(2*r) * (frameBudget row col U (t*d+1))^(2*r) * radius) ≤ η - tolerance)
    (hbad : ((Finset.univ.filter (fun σ => ¬ pairedProlongation (F := F) L σ)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree)) ^ t) ≤
        (2 : ℝ) ^ (gain * rad ^ (br - 1)))
    (hpaid : ((Finset.univ.filter (pairedProlongation (F := F) L)).card : ℝ) *
      (Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
        (t * η * (archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) + 1) ^ t)) ≤
        (2 : ℝ) ^ (-(gain * rad ^ dr) + 2 * gain * rad ^ (br - 1)))
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ (primesOverFinset place (𝓞 F)) →
      ∀ i j, A i j ∈ (Q484.Upper.nodeRing F) m)
    {S : Type}
    (target : ((Fin t → X) × (Fin t → Y)) → ℝ)
    (j : (Fin t → X) × (Fin t → Y)) (hj : target j = 1)
    (m : ℕ) (hm' : 0 < (m : ℝ)) (hq : 0 < q)
    (value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ)
    (diam delta : ℝ) (cmp : twoErrorAt target value diam delta)
    (steps : Finset S) (cost u len : S → ℝ) (C H γ ε scale data ideal loss : ℝ)
    (hstep : ∀ i ∈ steps, cost i ≤ u i * C + len i * H + len i * ε)
    (hu : ∑ i ∈ steps, u i = 1) (hlen : ∑ i ∈ steps, len i = 1 + 2 * γ)
    (hγ : 0 ≤ γ) (hdim : C + H ≤ scale + data + ε)
    (hgap : 1 ≤ scale - 2 * H)
    (hideal : (1 + γ) * scale + data - loss ≤ ideal)
    (hslack : ε + (1 + 2 * γ) * ε + loss ≤ γ / 2)
    (overhead tol Dhalf : ℝ) (hD : 0 < Dhalf)
    (hq' : m * Dhalf ≤ q) (hY : value target = t * ideal)
    (α β : ℝ)
    (σ₀ : F →ₐ[ℚ] ℂ) (M realError : ℝ)
    (realErr : ‖traceVector target - traceVector (fun ij => (σ₀ (mult⁻¹ * pathTensor A ij.1 ij.2)).re)‖ ≤ realError)
    (hsz : ∀ σ, ‖embeddedArray (fun ij : (Fin t → X) × (Fin t → Y) => mult⁻¹ * pathTensor A ij.1 ij.2) σ‖ ≤ M)
    (herr : realError + Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) * M ≤ α)
    (slots tailBits : ℝ)
    (count : ((primesOverFinset place (𝓞 F)).card : ℝ) *
      Fintype.card (MarkParam I J → Fin (t*d+1)) ≤ (2 : ℝ)^slots)
    (first : -(gain * rad ^ br) + gain * rad ^ (br - 1) + slots + 1 ≤ -tailBits)
    (second : -(gain * rad ^ dr) + gain * rad ^ (br + cr + 2) + 2 * gain * rad ^ (br - 1)
      + slots + 1 ≤ -tailBits)
    (room : α + (2 : ℝ)^(-tailBits) + β ≤ tol)
    (network : ∀ y : (MarkParam I J → Fin (t*d+1)) → MarkPower I J r,
      (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
      (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ radius) →
      ∃ model : Ideal (𝓞 F) → (MarkParam I J → Fin (t*d+1)) → (F →ₐ[L] ℂ) → X → Y → ℂ,
      (∀ v ∈ primesOverFinset place (𝓞 F), ∀ i (φ : F →ₐ[L] ℂ) l k,
        ‖correctedSite row col r a (φ.restrictScalars ℚ) U modulus hmodulus (canonicalFrame U hu₁) hu₁ i
          (P v l k) (y i) - model v i φ l k‖ ≤ tolerance) ∧
      Nonempty (SitePaths (primesOverFinset place (𝓞 F)) t m ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2)))
        model value (t * ∑ i ∈ steps, cost i) overhead β))
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) ,
    ReceivingBatch row col r f a p x U W Φ radius t d
end
end Q484.HeightGrid

namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
set_option autoImplicit false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
theorem receive_batch_of_matrix {I J F X Y : Type} [Field F] [NumberField F]
[Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
[Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
(row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

{Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p])
    (t d : ℕ)
    {Letter Words : Type} [Fintype Words] [DecidableEq Words]
    (c₀ : I → F) (height bits decay : ℝ) (hh : 0 ≤ height) (hb : 0 ≤ bits) (hd : 0 < decay)
    (base₀ N₀ factor₀ dOp dEnd jOp jEnd : ℕ)
    (AO BO : ℝ) (hAO : 1 ≤ AO) (hBO : 0 ≤ BO)
    (R₀ : ↥(primesOverFinset place (𝓞 F)) → MarkParam I J → ℝ)
    (pos₀ : ∀ v j, 0 ≤ R₀ v j)
    (hx₀ : ∀ v j, ‖(algebraMap ℚ_[p] (receiveField F p place v)) (x (.inl j))‖ ≤ R₀ v (.inl j) * (2:ℝ)^(-decay))
    (hc₀ : ∀ v i, ‖algebraMap F (receiveField F p place v) (c₀ i)‖ ≤ R₀ v (.inr i) * (2:ℝ)^(-decay))
    (z : F) (ops : Letter → Matrix X X F)
    (out : ∀ v, Word I J r → Matrix Y X (receiveField F p place v))
    (input : Matrix X Y F) (left : Matrix Y X F)
    (hleft : ∀ v, (z • left).map (algebraMap F (receiveField F p place v)) =
      ∑ w, pureCoordinates (2*r) (direction I J (receiveField F p place v)) w • out v w)
    (words : Words → List Letter) (length : ℕ) (hl : ∀ w, (words w).length ≤ length)
    (model : ∀ v, Letter → Matrix X X (receiveField F p place v))
    (hop : ∀ v l i j, ‖algebraMap F (receiveField F p place v) (ops l i j) - model v l i j‖ ≤
      (2 : ℝ)^(-41 * markedPrecision height bits t))
    (hβ : BO*(AO^length*BO) ≤ (2 : ℝ)^bits) 
    (hp : ∀ v l, MatrixExpansion c₀ (((eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)).comp (MvPolynomial.map (algebraMap F (receiveField F p place v))))) (R₀ v) base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height bits t)) dOp jOp AO (model v l))
    (ho : ∀ v w, MatrixExpansion c₀ (((eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)).comp (MvPolynomial.map (algebraMap F (receiveField F p place v))))) (R₀ v) base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height bits t)) dEnd jEnd BO (out v w))
    (hi₀ : ∀ v, MatrixExpansion c₀ (((eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)).comp (MvPolynomial.map (algebraMap F (receiveField F p place v))))) (R₀ v) base₀ N₀ factor₀ (seriesCutOrder decay (markedPrecision height bits t)) dEnd jEnd BO
      (input.map (algebraMap F (receiveField F p place v))))
    (hdeg : (seriesCutOrder decay (markedPrecision height bits t)) + (max (dEnd+(length*dOp+dEnd)) (jEnd+(length*jOp+jEnd))) + fixedDegree row col r f a ≤ d)
    (q : ℕ)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    (gain rad br cr dr charge : ℝ) (hg : 0 < gain) (hr : 2 ≤ rad)
    (hbase : rad ^ (-cr) * (Module.finrank ℚ L : ℝ) < 2) (hcost : charge ≤ gain * rad ^ (br - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f)
    (polar modulus : ℂ) (hmodulus : modulus ≠ 0) (v₁ : I → ℂ × ℂ) (z₁ : J → ℂ)
    (hu₁ : U.det ≠ 0) (D₁ l₁ k₁ j₁ : ℕ) (H₁ : ℕ → ℤ) (ε₁ : ℕ → ℝ)
    (hl₁ : stageCutoff r row col polar modulus U v₁ z₁ hmodulus hu₁ f a Φ ha read D₁ ≤ l₁)
    (hk₁ : l₁ ≤ k₁) (hk₂ : k₁ ≤ 2*l₁) (hL₁ : t*d+1 ≤ k₁^D₁)
    (prev : ∀ i < j₁, H₁ i ≤ ((2^(l₁^4) : ℕ) : ℤ) ∧ ε₁ i ≤ ((2:ℝ)^(2*l₁^5))⁻¹)
    (hW₁ : W = markedStage r (markNormalized row col polar modulus U v₁ z₁ 0 0) H₁ ε₁ j₁)
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix row col polar modulus u c) x ∈ W)
    (hrad₁ : ((2:ℝ)^(k₁^4))⁻¹ ≤ radius)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ht : 0 < t) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) (h₃ : (factor₀+1)*(seriesCutOrder decay (markedPrecision height bits t)) ≤ cap)
    (h₄ : (max (dEnd+(length*dOp+dEnd)) (jEnd+(length*jOp+jEnd))) ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * (jetLength factor₀ (seriesCutOrder decay (markedPrecision height bits t)) (dEnd+(length*dOp+dEnd)) (max (dEnd+(length*dOp+dEnd)) (jEnd+(length*jOp+jEnd))) * Real.logb 2 (cap : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance) :
    let cut := seriesCutOrder decay (markedPrecision height bits t)
    let degree₀ := dEnd+(length*dOp+dEnd)
    let jetDegree := max degree₀ (jEnd+(length*jOp+jEnd))
    let A := z • sliceMatrix ops words left input
    let φ : ∀ v, MvPolynomial (MarkParam I J) F →+* receiveField F p place v := fun (v : ↥(primesOverFinset place (𝓞 F))) => (eval ((algebraMap ℚ_[p] (receiveField F p place v)) ∘ x)).comp
      (MvPolynomial.map (algebraMap F (receiveField F p place v)))
    ∃ Term : Type, ∃ series : Ideal (𝓞 F) → (Words × Y) → Y → Word I J r → MarkSeries I J F Term,
    let P : Ideal (𝓞 F) → (Words × Y) → Y → Word I J r → MvPolynomial (MarkParam I J) F := fun (v : Ideal (𝓞 F)) (i : Words × Y) (j : Y) (w : Word I J r) => jetCut ((series v i j w).layer c₀) cut
    matrixResidual (L := L) row col r f a p place x t d cut jetDegree q A mult U W Φ radius η tolerance gain rad br cr dr modulus hmodulus hu₁ P := by
  intro cut degree₀ jetDegree A φ
  obtain ⟨Term,series,hA,coeff,degree,integral⟩ := MatrixExpansion.station_receive r
    (primesOverFinset place (𝓞 F)) c₀ (receiveField F p place) φ R₀
    (fun v => algebraMap F (receiveField F p place v)) z ops out input left hleft words length hl
    model height bits t hb hop hβ hp ho hi₀ pos₀ hAO hBO
  apply Exists.intro Term
  apply Exists.intro series
  intro P
  unfold matrixResidual
  intro hnear hbad hpaid hint S target j hj m hm hq value diam delta cmp steps cost u len C H γ ε scale data ideal loss hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq1 hY α β σ₀ M realError realErr hsz herr slots tailBits count first second room network htol hsmall size small budget
  exact receive_batch_of_series (X := Words × Y) (Y := Y) (L := L) (F := F) (S := S) (Term := Term) row col r f a p place x t d P series c₀ cut jetDegree hdeg
    (fun _ _ _ _ _ => rfl) degree A (fun _ => (2:ℝ)^bits) (fun _ => (2:ℝ)^(-decay))
    (fun _ => bits) (fun _ => decay) height hh (fun _ => Real.one_le_rpow (by norm_num) hb)
    (fun _ => by positivity) (fun _ => hb) (fun _ => hd) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun _ => station_receive_order (height := height) (b := bits) t hd) R₀ pos₀ hx₀ hc₀ coeff hA q e den hden hheight mult hmult hc
    imag hi gain rad br cr dr charge hg hr hbase hcost fw U ha W Φ radius read polar modulus hmodulus
    v₁ z₁ hu₁ D₁ l₁ k₁ j₁ H₁ ε₁ hl₁ hk₁ hk₂ hL₁ prev hW₁ stable hrad₁ η hη hη' ht base₀ N₀ factor₀
    degree₀ hbase₀ hN₀ integral cap h₁ h₂ h₃ h₄ h₅ fieldCost hqcost denCost tolerance htolerance
    hnear hbad hpaid hint target j hj m hm hq value diam delta cmp steps cost u len C H γ ε scale data ideal loss
    hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq1 hY α β σ₀ M realError realErr hsz herr
    slots tailBits count first second room network htol hsmall size small budget

#print axioms receive_batch_of_matrix
end
end Q484.HeightGrid
