import Q484.SignedFull.MarkedFamilyIdealNode
import Q484.SignedFull.MarkedFamilyIdealArithmetic
import Q484.SignedFull.MarkedFamilyNorm
import Q484.SignedFull.MarkedFamilyCorrection
import Q484.SignedFull.MarkedFamilyArithmetic
import Q484.HeightFull.ReceiveBudget
import Q484.HeightGrid.AbsorbScalar
import Q484.HeightGrid.ArchEstimates
import Q484.HeightGrid.DenominatorBudget
import Q484.HeightGrid.CanonicalFrame
import Q484.HeightGrid.InverseBound
import Q484.HeightGrid.SeriesDenom
import Q484.HeightGrid.NodesFixed
import Q484.HeightGrid.SitePaths
import Q484.Readout.PairedCoordinates
import Q484.HeightGrid.ArithmeticTrace
import Q484.HeightGrid.CorrectedSite
import Q484.HeightGrid.StageNear
namespace Q484.HeightGrid
open Q484.Signed
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 11000000 in
theorem cm_receive_ideal_chart {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {E : Type} [Field E] [CharZero E] (x : MarkParam I J → E)
    (emb : ∀ v, E →ₐ[ℚ] receiveField F p place v)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    {V : Type} [Fintype V] (n₀ : ℕ) (idx : V → Option (MarkIndex I J))
    (shift : Ideal (𝓞 F) → X → Y → MvPolynomial V F)
    (D : Ideal (𝓞 F) → X → Y → MvPolynomial (MarkParam I J) F)
    (eqD : ∀ v i j, D v i j = chartSubstitution row col n₀ idx (shift v i j))
    (T : Ideal (𝓞 F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (corr : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j, P v i j = chartWords r id (D v i j) (T v i j))
    {Term : Type} (series : Ideal (𝓞 F) → X → Y → Word I J r → MarkSeries I J F Term)
    (c₀ : I → F) (cut jetDegree : ℕ)
    (hdeg : cut + jetDegree + fixedDegree row col r f a ≤ d)
    (degD : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j, (shift v i j).totalDegree * 2 ≤ cut + jetDegree)
    (hp₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      T v i j w = jetCut ((series v i j w).layer c₀) cut)
    (degree : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w h, h ≤ cut →
      ∀ b ∈ (series v i j w).terms h, ((series v i j w).jet h b).totalDegree ≤ jetDegree)
    (A : Matrix X Y F) (B ratio bits decay : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (height : ℝ) (hh : 0 ≤ height)
    (hB : ∀ v, 1 ≤ B v) (hr₀ : ∀ v, 0 ≤ ratio v)
    (hbits : ∀ v, 0 ≤ bits v) (hdecay : ∀ v, 0 < decay v)
    (entryBound : ∀ v, B v ≤ (2 : ℝ)^(bits v))
    (ratioBound : ∀ v, ratio v ≤ (2 : ℝ)^(-decay v))
    (order : ∀ v, height + ((t : ℝ) + 1)*bits v ≤ ((cut : ℝ) + 1)*decay v)
    (pair : ∀ v i j, localPair (B v) ((2 : ℝ)^(-(height + (t : ℝ)*bits v)))
      (algebraMap F (receiveField F p place v) (A i j))
      (eval (((emb v) ∘ x) ∘ id)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (D v.val i j))))
    (q : ℕ)
    (e : Ideal (𝓞 F) → ℕ)
    (den : ↥(primesOverFinset place (𝓞 F)) → 𝓞 F) (hden : ∀ v, den v ∈ v.val ^ e v.val)
    (hheight : ∀ v, 1 ≤ ‖algebraMap F (receiveField F p place v)
      (algebraMap (𝓞 F) F (den v))‖ * (2 : ℝ)^height)
    (mult : F) (hmult : mult ≠ 0)
    (hc : discCost (enlargedIdeal q (primesOverFinset place (𝓞 F)) e) +
      (∑ σ : F →ₐ[ℚ] ℂ, Real.logb 2 ‖σ mult‖) / (Module.finrank ℚ F : ℝ) ≤ -(q : ℝ))
    {L : Type} [Field L] [NumberField L] [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
    (imag : L) (hi : imag ^ 2 = -1)
    [DecidablePred (pairedProlongation (F := F) L)]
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
    (ht : 0 < t) (base₀ N₀ factor₀ degree₀ : ℕ) (hbase₀ : 0 < base₀) (hN₀ : 0 < N₀)
    (envCost : ℝ)
    (env : Q484.Local.jointEnvelope (fun z => ∃ v ∈ primesOverFinset place (𝓞 F),
      ∃ i j d, (shift v i j).coeff d = z) envCost)
    (integral₀ : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w,
      (series v i j w).integralTerms c₀ base₀ N₀ factor₀ cut degree₀ jetDegree)

    (cap : ℕ) (h₁ : base₀ ≤ cap) (h₂ : N₀ ≤ cap) (h₃ : (factor₀+1)*cut ≤ cap)
    (h₄ : jetDegree ≤ cap) (h₅ : gridDenominator row col r f a ≤ cap)
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3)
    (hqcost : (q : ℝ) ≤ charge / 3)
    (denCost : (t : ℝ) * (envCost / Real.log 2 + jetLength factor₀ cut degree₀ jetDegree * Real.logb 2 (cap : ℝ)) ≤ charge / 3)
    (tolerance : ℝ) (htolerance : 0 ≤ tolerance)
    (hnear : jetBudget r (primesOverFinset place (𝓞 F)) P (t*d+1) (cut+jetDegree) *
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
        let φ₀ := (φ.restrictScalars ℚ).toRingHom.comp (eval (fun j => gridNode F (i j)))
        let Y₀ := tensorAction (2*r)
          (U.det⁻¹ • (markedIncrementMatrix row col (fullPoint a (some i)) modulus hmodulus
            (canonicalFrame U hu₁) U hu₁)⁻¹) (y i)
        ∃ (M₀ : Word I J r → ℂ) (δ₀ ε₀ : ℝ),
          model v i φ l k = ∑ w, M₀ w * Y₀ w ∧
          ‖φ₀ (rename id (D v l k)) - ∑ w, M₀ w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ δ₀ ∧
          ∑ w, ‖M₀ w - φ₀ (T v l k w)‖ ≤ ε₀ ∧
          ε₀ * ‖Y₀‖ + (δ₀ + ε₀) * ‖Y₀ (fun _ => .scalar)‖ ≤ tolerance) ∧
      Nonempty (SitePaths (primesOverFinset place (𝓞 F)) t m ((2 : ℝ) ^ (gain * rad ^ (br + cr + 2)))
        model value (t * ∑ i ∈ steps, cost i) overhead β))
    (htol : tol < 1) (hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1)
    (size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2))
    (small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
      (t * ideal + diam * (Real.log (Fintype.card ((Fin t → X) × (Fin t → Y))) / Real.log 2)) ≤ 1)
    (budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2) :
    CMMatrixBatch row col r f a x U W Φ radius t d := by
  let δ := fun v => (2 : ℝ)^(-(height + (t : ℝ)*bits v))
  have localBounds := fun v => receive_local_budget t cut (B v) (ratio v) height (bits v) (decay v)
    (hB v) (hr₀ v) hh (hbits v) (hdecay v) (entryBound v) (ratioBound v) (order v)
  have hd := fun v => (localBounds v).1
  have hδ := fun v => (localBounds v).2.1
  have hr₁ := fun v => (localBounds v).2.2.1
  have tail := fun v => (localBounds v).2.2.2.1
  have hsmallLoc := fun v => (localBounds v).2.2.2.2
  have htotal := receive_total_budget (D := MarkParam I J → Fin (t*d+1))
    (primesOverFinset place (𝓞 F)) α β tol _ _ slots tailBits count first second room
  have hne := (singleEmbeddingChoice imag hi σ₀).1
  have hradius : 0 ≤ radius := le_trans (by positivity) hrad₁
  have hU : ∀ v : ℂ × ℂ, Matrix.mulVec U (periodPair v) =
      periodPair (U.det • (canonicalFrame U hu₁).symm v) := (exists_frame U hu₁).choose_spec
  have hy : 1 ≤ frob target := by
    unfold frob
    rw [Real.le_sqrt (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    have h := Finset.single_le_sum (f := fun x => (target x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hj] at h
    exact h
  let b := cut + jetDegree
  have hp : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, (P v i j w).totalDegree ≤ b := by
    intro v hv i j w
    rw [corr v hv]
    refine chartWords_degree r id _ _ ?_ ?_ w
    · rw [eqD]
      exact (chartSubstitution_degree row col n₀ idx _).trans (degD v hv i j)
    intro l
    rw [hp₀ v hv]
    exact (series v i j l).trunc_degree c₀ cut jetDegree (degree v hv i j l)
  let raw := fun (v : ↥(primesOverFinset place (𝓞 F))) i j w =>
    eval ((emb v) ∘ x) (MvPolynomial.map (algebraMap F (receiveField F p place v)) (P v.val i j w))
  let original := fun (v : ↥(primesOverFinset place (𝓞 F))) i j =>
    absorbScalar r (algebraMap F (receiveField F p place v) (A i j)) (raw v i j)
  have exactA (v : ↥(primesOverFinset place (𝓞 F))) i j :
      algebraMap F (receiveField F p place v) (A i j) =
        ∑ w, original v i j w * pureCoordinates (2*r) (direction I J (receiveField F p place v)) w :=
    absorbScalar_eq r _ (raw v i j)
  have hf (v : ↥(primesOverFinset place (𝓞 F))) i j :
      ‖algebraMap F (receiveField F p place v) (A i j)‖ ≤ B v := by
    exact (pair v i j).1
  have he (v : ↥(primesOverFinset place (𝓞 F))) i j w :
      ‖original v i j w - eval ((emb v) ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (P v.val i j w))‖ ≤ δ v := by
    have aux := (pair v i j).2.2
    rw [chartWords_eval r _ _ id _ (T v.val i j), ← corr v.val v.property] at aux
    apply absorbScalar_error r _ (raw v i j) (receive_ultra F p place v) aux
    change ‖raw v i j w - raw v i j w‖ ≤ δ v
    rw [sub_self,norm_zero]
    exact (hd v).le
  let n := jetDenominator base₀ N₀ factor₀ cut degree₀ jetDegree
  have hn : 0 < n := jetDenominator_pos hbase₀ hN₀ _ _ _ _
  have clearT : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, clearsGrid n (T v i j w) := by
    intro v hv i j w
    rw [hp₀ v hv]
    exact (integral₀ v hv i j w).clear
  let b₀ := gridDenominator row col r f a
  have hb₀ : 0 < b₀ := (fixed_grid_denominator row col r f a).choose_spec.1
  have fixed : ∀ w, clearsGrid b₀ (coefficients row col r f a F w) :=
    (fixed_grid_denominator row col r f a).choose_spec.2 F
  have stage := (Filter.eventually_atTop.1 (stage_near r row col polar modulus U v₁ z₁
    hmodulus hu₁ f a Φ ha read D₁)).choose_spec l₁ hl₁ H₁ ε₁ j₁ prev
  dsimp only at stage
  rw [← hW₁] at stage
  obtain ⟨strict,y,wy,ky,hclose⟩ := stage stable k₁ hk₁ hk₂ (t*d+1) hL₁
  have near := fun i => (hclose i).trans hrad₁
  obtain ⟨model₀,approx₀,⟨paths⟩⟩ := network y wy ky near
  obtain ⟨G,hG,normG,clearG⟩ := env.ideal
  let GI := G * Ideal.span {(n : 𝓞 F)} * Ideal.span {(b₀ : 𝓞 F)}
  obtain ⟨hGI,costGI⟩ := cm_norm_budget G hG hn hb₀ normG
  have clear : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ node : MarkParam I J → Fin (t*d+1),
      ∀ i j, Q484.Smooth.IdealClears GI
        (eval (fun k => gridNode F (node k)) (contract row col r f a (P v i j))) := by
    intro v hv node i j
    rw [corr v hv,eqD]
    exact cm_contract_ideal row col r f a id _ _ G node
      (cm_chart_ideal_node row col n₀ idx _ G (fun d => clearG _ ⟨v,hv,i,j,d,rfl⟩) node)
      (clearT v hv i j) fixed
  have denBound := jetDenominator_log_bound (degree := degree₀)
    hbase₀ hN₀ hb₀ h₁ h₂ h₃ h₄ h₅
  have totalDen := (mul_le_mul_of_nonneg_left
    (costGI.trans (add_le_add le_rfl denBound)) (Nat.cast_nonneg t)).trans denCost
  have disc : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (Ideal.absNorm GI : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ charge := by
    change (t:ℝ) * (Real.logb 2 (Ideal.absNorm GI : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ charge / 3 at totalDen
    linarith only [fieldCost,hqcost,totalDen]
  let frame := frameBudget row col U (t*d+1)
  have frame₀ := frameBudget_nonneg row col U (t*d+1)
  have frame₁ := frameBudget_bound row col U (t*d+1) (Nat.succ_pos _)
  let arch := archBudget row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) b
  have arch₀ := archBudget_nonneg row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) b
  have arch₁ := archBudget_bound row col r f a (primesOverFinset place (𝓞 F)) P (t*d+1) (Nat.succ_pos _) b hp
  have estimates := arch_estimates row col r f a U (primesOverFinset place (𝓞 F)) P
    (t*d+1) (Nat.succ_pos _) b hp (pairedProlongation (F := F) L) t radius η _ _ hradius
    (hnear.trans (sub_le_self _ htolerance)) hbad hpaid
  let corrected := fun (v : Ideal (𝓞 F)) (i : MarkParam I J → Fin (t*d+1)) (σ : F →ₐ[ℚ] ℂ) l k =>
    pairedCoordinates (model₀ v i) σ (l,k)
  refine cm_receive_ideal_arithmetic row col r f a p place x emb t d P b hdeg hp A B δ hB hd hδ hf original exactA he
    q e den hden height hheight mult hmult hc hsmallLoc imag hi (pairedProlongation (F := F) L) pairedProlongation_good pairedProlongation_conj gain rad br cr dr charge
    hg hr hbase hcost fw corrected η hη hη' ht GI hGI clear disc ?_ hint U W Φ radius target
    j hj hy m hm' hq value diam delta cmp steps cost u len C H γ ε scale data ideal loss
    hstep hu hlen hγ hdim hgap hideal hslack overhead tol Dhalf hD hq' hY α β σ₀ hne M realError
    realErr hsz herr htotal ?_ htol hsmall size small budget
  · intro v hv i
    obtain ⟨norms,bad,total⟩ := estimates v hv
    have bound (σ : F →ₐ[ℚ] ℂ) := contract_node_bound row col r f a σ (t*d+1)
      (P v) i arch arch₀ (arch₁ v hv σ)
    refine ⟨?_,?_,?_⟩
    · intro σ hσ l k
      have aux₀ (φ : F →ₐ[L] ℂ) l k :=
        (correctedSite_error row col r f a (φ.restrictScalars ℚ) U modulus hmodulus (canonicalFrame U hu₁) hu₁ hU i
          (P v l k) (y i) radius (near i)).trans
            ((mul_le_mul (Finset.sum_le_sum (fun w _ =>
              nodeMass_bound (φ.restrictScalars ℚ) (t*d+1) (P v l k w) i))
              (mul_le_mul_of_nonneg_right (inverse_node_bound row col modulus hmodulus (canonicalFrame U hu₁) U hu₁ hU
                r (t*d+1) a i frame frame₀ frame₁) hradius)
              (mul_nonneg (norm_nonneg _) hradius)
              (Finset.sum_nonneg (fun w _ => (norm_nonneg _).trans
                (nodeMass_bound (φ.restrictScalars ℚ) (t*d+1) (P v l k w) i)))).trans
                ((mul_le_mul_of_nonneg_right (jetBudget_bound r (primesOverFinset place (𝓞 F)) P
                  (t*d+1) (Nat.succ_pos _) b hp v hv (φ.restrictScalars ℚ) l k)
                  (by positivity)).trans hnear))
      have err (φ : F →ₐ[L] ℂ) l k :
          ‖correctedSite row col r a (φ.restrictScalars ℚ) U modulus hmodulus (canonicalFrame U hu₁) hu₁ i
            (P v l k) (y i) - model₀ v i φ l k‖ ≤ tolerance := by
        obtain ⟨M₀,δ₀,ε₀,eq,rawD,rawT,cost⟩ := approx₀ v hv i φ l k
        rw [corr v hv,eq]
        exact cm_chart_error r id (D v l k) (T v l k)
          ((φ.restrictScalars ℚ).toRingHom.comp (eval (fun j => gridNode F (i j)))) M₀ _ rawD rawT cost
      have aux (φ : F →ₐ[L] ℂ) l k :
          ‖(φ.restrictScalars ℚ) (eval (fun j => gridNode F (i j)) (contract row col r f a (P v l k))) -
            model₀ v i φ l k‖ ≤ η := by
        exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (aux₀ φ l k) (err φ l k)).trans
          (le_of_eq (sub_add_cancel η tolerance)))
      exact (norm_le_pi_norm _ (l,k)).trans (pairCoord_error imag hi
        (model₀ v i)
        (fun l k => eval (fun j => gridNode F (i j)) (contract row col r f a (P v l k)))
        hη aux σ (Finset.mem_filter.mp hσ).2)
    · refine (Finset.sum_le_sum ?_).trans bad
      intro σ _
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (bound σ) t) (by positivity)
    · refine (Finset.sum_le_sum ?_).trans total
      intro σ _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (add_le_add (bound σ) le_rfl) t) (by positivity)) (by positivity)
  · intro lift valid
    obtain ⟨net⟩ := paths.network lift valid
    obtain ⟨support,coeff,rounded,hround,approx,model⟩ := net.select imag hi
    exact ⟨support,coeff,rounded,hround,approx,fun _ _ _ _ _ => model⟩

end
end Q484.HeightGrid
