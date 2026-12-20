import Q484.Quant.DiscError
import Q484.JointCrystal.ManyArithmeticTrace
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral Q484.Quant
open NumberField MvPolynomial Filter Q484.Scales
open scoped NumberField Classical

set_option maxHeartbeats 1800000 in
/-- The endpoint and its replacement are fixed before the receiving
identity is tested. All powers use the same integral interpolation grid. -/
theorem many_fixed_endpoint_budget {m D : ℕ → ℕ} (scale : PaperScale m D)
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
    ∃ lift : Ideal (𝓞 F) → L → F, (∀ v ∈ s, ∀ i, size v i (lift v i)) ∧
    ∃ r : Residues receiving F ((Fin t → I) × (Fin t → J)) q R,
      r.A = A ∧ r.ξ = ξ ∧ r.s = s ∧
      rawTraceArray r.s r.samples r.ξ r.A r.lift r.T =
        rawTraceArray s (fun _ => Finset.univ) ξ A lift T ∧
      ∀ Y rounded : ((Fin t → I) × (Fin t → J)) → ℝ,
      ‖traceVector Y - rawVector ξ A‖ ≤ (2:ℝ) ^ (-((auxU u (m n):ℝ)^390)) →
      ‖(∑ v ∈ s, ∑ i, model v i (lift v i)) - traceVector rounded‖ ≤ (2:ℝ) ^ (-((auxU u (m n):ℝ)^390)) →
      frob (Y - rounded - fun j => (Algebra.trace ℚ F
        (rawTraceArray r.s r.samples r.ξ r.A r.lift r.T j) : ℝ)) ≤
        (2:ℝ) ^ (-((auxU u (m n):ℝ)^380)) := by
  filter_upwards [disc_error_herr scale u e l w hu hb₀ hc₀ hg] with n bound
  intro F I J V S E _ _ _ _ N k Bₚ a₀ fp fa _ _ _ _ _ _ _ s R K _ _ σ hσ ultra hr τ hτ hultra
    t d endpoint term x B P hb hP deg hsize entries q ξ cost hcost hq hnorm hs loc hξ hp hv hn hw
    receiving L A T model size select hA
  obtain ⟨lift,hl,r,ra,rξ,rs,hX,err⟩ :=
    many_fixed_endpoint_trace k Bₚ a₀ fp fa s R K σ hσ ultra hr τ hτ hultra
      t d endpoint term x B P hb hP deg hsize entries q ξ cost hcost hq hnorm hs loc hξ
      model size (fun _ _ => discTraceError P (smoothR (m n)) b c g) select hA
  refine ⟨lift,hl,r,ra,rξ,rs,hX,?_⟩
  intro Y rounded hy hz
  exact (err Y rounded).trans (bound P hp V _ s _ hv hn hw _ _ _ hy hz le_rfl)

end Q484.JointCrystal
