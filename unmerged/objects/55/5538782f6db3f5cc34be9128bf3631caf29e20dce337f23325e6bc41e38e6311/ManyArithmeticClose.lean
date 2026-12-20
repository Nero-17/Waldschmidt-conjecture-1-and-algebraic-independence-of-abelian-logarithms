import Q484.JointCrystal.ManyRealCost
import Q484.JointCrystal.ManyArithmeticBudget
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral Q484.Quant
open NumberField MvPolynomial Filter Q484.Scales
open scoped NumberField Classical

set_option maxHeartbeats 3200000 in
/-- The endpoint and its replacement are fixed before the receiving
identity is tested. All powers use the same integral interpolation grid. -/
theorem many_fixed_endpoint_close {m D : ℕ → ℕ} (scale : PaperScale m D)
    (u e l w : ℕ) (hu : 0 < u) {b c g : ℝ} (hb₀ : 0 < b) (hc₀ : 0 ≤ c) (hg : b+c+3 < g) :
    ∀ᶠ n in atTop, ∀ {F I J V S E : Type} [NormedField E] [CharZero E]
    [Fintype S] [DecidableEq S] {N : ℕ}
    (k : ℕ) (Bₚ : S → Frame E) (a₀ : ManyNode S N) (fp fa : E) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (𝓞 F))) (R : Ideal (𝓞 F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (τ : ∀ v, K v →+* E) (hτ : ∀ v z, ‖τ v z‖ = ‖z‖)
    (hultra : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (t d : ℕ) (endpoint : Matrix I J F)
    (term : Ideal (𝓞 F) → Matrix I J (MvPolynomial V F))
    (x : ∀ v, V → K v) (B P : ℝ) (hb : 1 ≤ B) (hP : 0 ≤ P)
    (deg : ∀ v i j, (MvPolynomial.map (σ v) (term v.val i j)).totalDegree ≤ d)
    (hsize : ∀ v i j, ‖σ v (endpoint i j)‖ ≤ B)
    (entries : ∀ v i j, ∃ a b : (Fin (2*k) → Letter S) → E,
      τ v (σ v (endpoint i j)) =
        ∑ w, a w * pureCoordinates (2*k) (manyDirection S E) w ∧
      τ v (eval (x v) (MvPolynomial.map (σ v) (term v.val i j))) =
        ∑ w, b w * manyReceivingJet k Bₚ a₀ fp fa w ∧
      ∀ w, ‖a w - b w‖ ≤ (2 : ℝ)^(-30*P) * B)
    (q : ℕ) (ξ : F) (cost : ↥s → ℝ)
    (hcost : ∀ v, ‖σ v ξ‖ * (B * B ^ t) ≤ (2 : ℝ) ^ cost v)
    (hq : ∀ v, cost v + q ≤ 30 * P)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (hξ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ)
    (hp : (m n : ℝ) ≤ P) (hv : s.card ≤ m n ^ e) (hn : t*((0+1)*d)+1 ≤ m n ^ l)
    (hw : Fintype.card V ≤ w),
    let receiving := manyReceivingJet k Bₚ a₀ fp fa =
      pureCoordinates (2*k) (manyDirection S E)
    let L := V → Fin (t*((0+1)*d)+1)
    let A := fun ij : (Fin t → I) × (Fin t → J) => pathTensor endpoint ij.1 ij.2
    let T := fun v (a : L) (ij : (Fin t → I) × (Fin t → J)) =>
      pathTensor ((term v).map (eval (fun u => gridNode F (a u)))) ij.1 ij.2
    ∀ (model : Ideal (𝓞 F) → L → F → EuclideanSpace ℂ ((Fin t → I) × (Fin t → J)))
      (size : Ideal (𝓞 F) → L → F → Prop)

      (_ : ∀ v ∈ s, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q R (T v i) ∧
        ‖rawVector z (T v i) - model v i z‖ ≤ discTraceError P (smoothR (m n)) b c g ∧ size v i z)
      (_ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M),
    let J₀ := (Fin t → I) × (Fin t → J)
    ∀ {E₀ I₀ A₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀]
      (W : Submodule ℂ E₀) (Φ : E₀ →L[ℂ] ℂ) (Z : I₀ → E₀)
      (Y : J₀ → ℝ) (j : J₀) (hj : Y j = 1) (hy : 1 ≤ frob Y)
      (hm : 0 < (m n : ℝ)) (hq₀ : 0 < q)
      (frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
        ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
          algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y)
      (value : (J₀ → ℝ) → ℝ) (diam delta : ℝ) (cmp : twoErrorAt Y value diam delta)
      (steps : Finset A₀) (price mass len : A₀ → ℝ) (C H γ ε sc data ideal δ : ℝ)
      (hstep : ∀ i ∈ steps, price i ≤ mass i * C + len i * H + len i * ε)
      (hsum : ∑ i ∈ steps, mass i = 1) (hlen : ∑ i ∈ steps, len i = 1 + 2 * γ)
      (hγ : 0 ≤ γ) (hdim : C + H ≤ sc + data + ε)
      (hgap : 1 ≤ sc - 2 * H) (hideal : (1 + γ) * sc + data - δ ≤ ideal)
      (hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2)
      (overhead : ℝ) (hi : 0 ≤ ideal) (hd : 0 ≤ diam) (hd' : 0 ≤ delta)
      (hprec : (m n : ℝ) * (4 * (1 + t * ideal + diam * (Real.log (Fintype.card J₀) / Real.log 2))) ≤ q)
      (hY : value Y = t * ideal) (hgain : 2 + 4 * delta + 2 * overhead < t * γ)
      (htol : (2:ℝ) ^ (-((auxU u (m n):ℝ)^380)) ≤ Real.log 2 / (3 * (4 * (1 + (t * ideal + diam * (Real.log (Fintype.card J₀) / Real.log 2))))))
      (hinit : ‖traceVector Y - rawVector ξ A‖ ≤ (2:ℝ) ^ (-((auxU u (m n):ℝ)^390)))
      (build : ∀ lift : Ideal (𝓞 F) → L → F, (∀ v ∈ s, ∀ i, size v i (lift v i)) →
        ∃ (support : J₀ → Finset ℤ) (coeff : J₀ → ℤ → ℤ),
        let rounded := fun i => dyadicTrunc (support i) (coeff i) (m n)
        ‖(∑ v ∈ s, ∑ i, model v i (lift v i)) - traceVector rounded‖ ≤ (2:ℝ) ^ (-((auxU u (m n):ℝ)^390)) ∧
        (W ⊓ LinearMap.ker Φ.toLinearMap < W →
          ∀ y : I₀ → E₀, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
          (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^((m n)^4))⁻¹) →
          Nonempty (ModelData J₀ rounded (value rounded) (t * ∑ i ∈ steps, price i) overhead))),
      Nonempty (Arithmetic W Φ Z (m n) receiving) := by
  filter_upwards [disc_error_herr scale u e l w hu hb₀ hc₀ hg] with n bound
  intro F I J V S E _ _ _ _ N k Bₚ a₀ fp fa _ _ _ _ _ _ _ s R K _ _ σ hσ ultra hr τ hτ hultra
    t d endpoint term x B P hb hP deg hsize entries q ξ cost hcost hq hnorm hs loc hξ hp hv hn hw
    receiving L A T model size select hA J₀ E₀ I₀ A₀ _ _ W Φ Z Y j hj hy hm hq₀ frac value diam delta
    cmp steps price mass len C H γ ε sc data ideal δ hstep hsum hlen hγ hdim hgap hideal hslack
    overhead hi hd hd' hprec hY hgain htol hinit build
  obtain ⟨lift,hl,r,_,_,_,hX⟩ :=
    many_fixed_endpoint_residues k Bₚ a₀ fp fa s R K σ hσ ultra hr τ hτ hultra
      t d endpoint term x B P hb hP deg hsize entries q ξ cost hcost hq hnorm hs loc hξ
      (fun v i z => ‖rawVector z (T v i) - model v i z‖ ≤ discTraceError P (smoothR (m n)) b c g ∧ size v i z) select hA
  obtain ⟨support,coeff,hend,models⟩ := build lift (fun v h i => (hl v h i).2)
  exact many_real_cost_trace W Φ Z Y j hj hy (m n) q hm hq₀ R frac r support coeff _ rfl
    value diam delta cmp steps price mass len C H γ ε sc data ideal δ hstep hsum hlen hγ hdim hgap hideal hslack
    t overhead (Nat.cast_nonneg _) hi hd hd' hprec hY s (fun _ => Finset.univ) ξ A lift T hX
    (fun v i => model v i (lift v i)) (fun _ _ => discTraceError P (smoothR (m n)) b c g)
    _ _ hinit (fun v h i _ => (hl v h i).1) hend (bound P hp V _ s _ hv hn hw _ _ _ le_rfl le_rfl htol)
    models hgain

end Q484.JointCrystal
