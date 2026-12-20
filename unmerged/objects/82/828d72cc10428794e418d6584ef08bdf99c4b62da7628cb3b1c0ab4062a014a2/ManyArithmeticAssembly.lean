import Q484.JointCrystal.ManyArithmeticSite
import Q484.JointCrystal.ManyArithmeticWord
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral Q484.Quant
open Q484.Smooth NumberField MvPolynomial Filter Q484.Scales
open scoped NumberField Classical

set_option maxHeartbeats 3200000 in
/-- The endpoint and its replacement are fixed before the receiving
identity is tested. All powers use the same integral interpolation grid. -/
theorem many_arithmetic_assembly {m D : ℕ → ℕ} (scale : PaperScale m D)
    (u e l w : ℕ) (hu : 0 < u) {b c g : ℝ} (hb₀ : 0 < b) (hc₀ : 0 ≤ c) (hg : b+c+3 < g) :
    ∀ᶠ n in atTop, ∀ {F I J S E : Type} [NormedField E] [CharZero E]
    [Fintype S] [DecidableEq S] {N : ℕ}
    (k : ℕ) (Bₚ : S → Frame E) (a₀ : ManyNode S N) (fp fa : E) [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : Finset (Ideal (𝓞 F))) (R : Ideal (𝓞 F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (τ : ∀ v, K v →+* E) (hτ : ∀ v z, ‖τ v z‖ = ‖z‖)
    (hultra : ∀ x y : E, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (t : ℕ) (U : I → J → Words S k → F) (T₀ : Ideal (𝓞 F) → I → J → Words S k → F)
    (x : ∀ v, Option (Letter S) → K v) (B P : ℝ) (hb : 1 ≤ B) (hP : 0 ≤ P)
    (hdet : ∀ i, (Bₚ i).det = 1)
    (hx : ∀ v j, τ v (x v j) = manyWordPoint Bₚ a₀ fp fa j)
    (he : ∀ v i j w, ‖τ v (σ v (U i j w)) - τ v (σ v (T₀ v.val i j w))‖ ≤ (2 : ℝ)^(-30*P) * B)

    (hsize : ∀ v i j, ‖σ v (manyWordEndpoint U i j)‖ ≤ B)
    (q : ℕ) (ξ : F) (cost : ↥s → ℝ)
    (hcost : ∀ v, ‖σ v ξ‖ * (B * B ^ t) ≤ (2 : ℝ) ^ cost v)
    (hq : ∀ v, cost v + q ≤ 30 * P)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖)
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (𝓞 F), m.IsMaximal → ∀ z u : 𝓞 F,
      u ∉ m → algebraMap (𝓞 F) F z / algebraMap (𝓞 F) F u ∈ R m)
    (hξ : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ)
    (hp : (m n : ℝ) ≤ P) (hv : s.card ≤ m n ^ e) (hn : t*((0+1)*(2*k+1))+1 ≤ m n ^ l)
    (hw : Fintype.card (Option (Letter S)) ≤ w),
    let receiving := manyReceivingJet k Bₚ a₀ fp fa =
      pureCoordinates (2*k) (manyDirection S E)
    let L := Option (Letter S) → Fin (t*((0+1)*(2*k+1))+1)
    let A := fun ij : (Fin t → I) × (Fin t → J) => pathTensor (manyWordEndpoint U) ij.1 ij.2
    let T := fun v (a : L) (ij : (Fin t → I) × (Fin t → J)) =>
      pathTensor ((manyWordTerm T₀ (manyWordPolynomial F k) v).map (eval (fun u => gridNode F (a u)))) ij.1 ij.2
    let ρ := smoothR (m n)
    ∀ {K₀ E₁ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ F] [FiniteDimensional K₀ F]
      [IsGalois K₀ F] [IsScalarTower ℚ K₀ F] [Algebra K₀ ℂ] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      (ii : K₀) (hii : ii ^ 2 = -1) (ht : 0 < t) (hR : R = Q484.Upper.nodeRing F)
      (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
      (hgood : ∀ φ : F →ₐ[K₀] ℂ, good (φ.restrictScalars ℚ))
      (hconj : ∀ σ, good σ → good (conjEmbedding σ))
      (hp₀ : 0 < P) (hr₀ : 2 ≤ ρ) (hsmall : ρ ^ (-c) * (Module.finrank ℚ K₀ : ℝ) < 2)
      (cover : DiscCover F) (k₁ e₁ N₁ : ℕ) (hm₀ : 0 < m n) (S₁ : Finset ℕ) (hS : ∀ p ∈ S₁, Nat.Prime p)
      (hL : Q484.Division.divisionBoundConstant K₀ S₁ ≤ (m n : ℝ))
      (hN : 0 < N₁) (hn₁ : N₁ ≤ m n ^ k₁) (hd₁ : Module.finrank K₀ F ≤ N₁ ^ e₁)
      (hu₁ : Q484.Division.unramifiedOutside K₀ F (S₁ ∪ N₁.primeFactors))
      (hlog : ((2 * (k₁ * (e₁+1) + 1) : ℕ) : ℝ) * Real.logb 2 (m n : ℝ) ≤ P * ρ ^ (b - 1) / 3)
      (hq₁ : (q : ℝ) ≤ P * ρ ^ (b - 1) / 3)
      (coord : I → J → E₁ →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
      (Y₁ : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → E₁)
      (localData : ∀ v ∈ s, ∀ a : L,
        let M := (manyWordTerm T₀ (manyWordPolynomial F k) v).map (MvPolynomial.eval fun u => gridNode F (a u))
        ∃ (G : Ideal (𝓞 F)) (X : (F →ₐ[ℚ] ℂ) → E₁) (δ : ℝ),
        G ≠ ⊥ ∧ (∀ i j, IdealClears G (M i j)) ∧
        (t : ℝ) * (Real.logb 2 (Ideal.absNorm G : ℝ) / (Module.finrank ℚ F : ℝ)) ≤ P * ρ ^ (b - 1) / 3 ∧
        (∀ (φ : F →ₐ[ℚ] ℂ) i j, φ (M i j) = coord i j (X φ)) ∧ 0 ≤ δ ∧ δ ≤ 1 ∧
        (∀ i ∈ Finset.univ.filter good, ‖X i - Y₁ v a i‖ ≤ δ) ∧
        (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
          Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) * ‖X i‖ ^ t) ≤ (2:ℝ) ^ (P * ρ ^ (b - 1)) ∧
        (∑ i ∈ Finset.univ.filter good, Real.sqrt (Fintype.card ((Fin t → I) × (Fin t → J))) *
          (t * δ * (‖X i‖ + 1) ^ t)) ≤ (2:ℝ) ^ (-(P * ρ ^ g) + 2 * P * ρ ^ (b - 1)))
      (hA : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M),
    let model := fun v a (z : F) => ∑ φ ∈ Finset.univ.filter good, φ z • sampleTensorFrob coord t (Y₁ v a φ)
    let size := fun (_ : Ideal (𝓞 F)) (_ : L) (z : F) => ∀ φ ∈ Finset.univ.filter good, ‖φ z‖ ≤ (2:ℝ) ^ (P * ρ ^ (b+c+2))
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
  filter_upwards [many_word_close scale u e l w hu hb₀ hc₀ hg] with n close
  intro F I J S E _ _ _ _ N k Bₚ a₀ fp fa _ _ _ _ _ _ s R K _ _ σ hσ ultra hr τ hτ hultra
    t U T₀ x B P hb hP hdet hx he hsize q ξ cost hcost hq hnorm hs loc hξ hp hv hn hw
    receiving L A T ρ K₀ E₁ _ _ _ _ _ _ _ _ _ ii hii ht hR good _ hgood hconj hp₀ hr₀ hsmall
    cover k₁ e₁ N₁ hm₀ S₁ hS hL hN hn₁ hd₁ hu₁ hlog hq₁ coord hc Y₁ localData hA model size
  refine close k Bₚ a₀ fp fa s R K σ hσ ultra hr τ hτ hultra t (2*k+1) U T₀ x B P hb hP hdet hx he
    (fun v => manyWordTerm_degree (σ v) T₀ v.val) hsize q ξ cost hcost hq hnorm hs loc hξ hp hv hn hw
    model size ?_ hA
  intro v hv₀ a z
  obtain ⟨G,X,δ,hG,clears,hden,site,hd0,hd1,near,bad,budget⟩ := localData v hv₀ a
  rw [hR]
  exact many_arithmetic_site ii hii q t ht k T₀ v a good hgood hconj P ρ b c g hp₀ hr₀ hsmall
    cover hm₀ S₁ hS hL hN hn₁ hd₁ hu₁ hlog hq₁ G hG clears hden coord hc X (Y₁ v a) site
    hd0 hd1 near bad budget z

end Q484.JointCrystal
