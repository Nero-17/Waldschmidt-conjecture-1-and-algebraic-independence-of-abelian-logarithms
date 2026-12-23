import N50OriginalPriceTransport
import N50FixedTerminalSample
import Q484.Spectral.N6FluxBoundary
import Q484.Spectral.N6PriceBoundary
import Q484.Spectral.SweepThresholdRates
import N50_Dyadic
import N50_Boundary
import N50_FluxLemma
import N50_MeshFlux
import N50_MeshCost
import N50_Entropy
import N50FixedDrawErrors
import Q484.Spectral.LatticeHeightRate
import Q484.Spectral.LatticeMeshBits
import Q484.Spectral.LatticeInputSize
import Q484.Spectral.SweepOrder
import Q484.Spectral.DirectionChoice
import Q484.Spectral.GridUniformNonneg
import Q484.Tensor.ProbeOriginalNatural
import Q484.Tensor.ProbeOriginalData

namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Real Finset Filter
open scoped Classical Topology
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem n50_apply_terminal_flux (extension : atg33Placement25)
    (comparison : atg34Comparison25) (boundary : ATG58Boundary71Plane25) :
    unitTerminalFlux n6CompleteTargets :=
  n6FluxBoundary (n6PriceBoundary (fun T ht => (n6CompleteData T ht).full)
    (n50_recovery114 extension comparison boundary).1)

private theorem n50_apply_end {N w B δ C₀ C₁ charge flux loss : ℝ}
    (low : -(C₁*δ*N) ≤ flux - N*w)
    (bd : flux ≤ N*B + 2*δ*(C₀*N) + charge + loss) :
    N*w ≤ N*(B + (2*C₀+C₁)*δ) + (charge+loss) := by
  linarith only [low,bd]

/-- The mesh error coefficient is chosen before the spacing. The terminal
family stays fixed at all scales, and the two tails use the priced draw. -/
theorem n50_apply (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {r : ℕ} [Nontrivial (Fin r)] {S J U : Type} [Fintype S] [Fintype J] [Fintype U]
    (e : S ≃ Fin r) (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ) (hq : 0 < q)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (p : Fin r → ℝ × ℝ) (hp : Function.Injective p)
    (j : Fin r ↪ U) (x : U → ℝ × ℝ) (hj : ∀ i, x (j i) = p i)
    {L M : ℝ} (tree : TreeSpan x Set.univ L) (hM : 0 ≤ M)
    (hz : geodesicLogBound (p ∘ e) D (fun i => (Z i : ℂ)) M) (l u : ℝ) :
    let Y := originalIndicator support A D read
    let ε := frob (Y-Z-G) / frob Y
    let w := ∑ a, Real.logb 2 (Fintype.card (A a)) * Q484.Tensor.δ ((p ∘ e) '' support a)
    let B := M + (l+u)*(siteDiameter p * (log (Fintype.card (∀ i, D i)) / log 2)) +
      L * patternEntropy (min (l+u) (2/3))
    log (1+3*ε) / log 2 < l → (b : ℝ) / (b + (q : ℝ)) < u →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∃ loss : ℕ → ℝ, Tendsto (fun R => loss R / (R:ℝ)^(r+2)) atTop (𝓝 0) ∧
        ∀ᶠ R : ℕ in atTop, (R:ℝ)^(r+2) * w ≤
          (R:ℝ)^(r+2) * (B + C * δ) + loss R := by
  intro Y ε w B hl hu
  let P : ∀ R, J → FixedPorts r R := fun R => originalPorts R e.toEmbedding support A ha
  let origin : ℝ × ℝ := ∑ i, p i
  let N := fun R : ℕ => R^(r+2)
  let h := fun R => b * (R*N R)
  let g : Fin r → ℝ := fun i => i.val
  have hg : Function.Injective g := by
    intro i k he
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = k.val from he)
  have sites : ∀ R a, (P R a).sites = (P 0 a).sites := fun _ _ => rfl
  have dims : ∀ R a, (P R a).m = (P 0 a).m := fun _ _ => rfl
  have ne := originalPorts_nonempty 0 e.toEmbedding support A ha hs
  choose star meas mem largest using fun a => directionChoice
    (fun d i => direction d (p i)) (fun i => direction_measurable (p i)) (P 0 a).sites (ne a)
  have H : MeshChamberData P p direction star := ⟨sites,hp,mem,largest⟩
  have weight : (∑ a, Real.logb 2 (P 0 a).m * Q484.Tensor.δ ((P 0 a).sites.image p)) = w := by
    refine sum_congr rfl fun a _ => ?_
    unfold P
    rw [Finset.coe_image,originalPorts_coordinates 0 e.toEmbedding support A ha
      (p ∘ e) p (fun _ => rfl) a] <;> rfl
  obtain ⟨C₀,hc,mass⟩ := n50_boundary (fun a => (P 0 a).sites) (fun a => (P 0 a).m)
  obtain ⟨C₁,hc₁,mesh⟩ := n50_mesh_flux P sites dims p origin star meas mem largest
  have he : 0 ≤ ε := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hl0 : 0 ≤ l := le_trans (div_nonneg (log_nonneg (le_add_of_nonneg_right (mul_nonneg (by norm_num) he)))
    (log_nonneg (by norm_num))) hl.le
  have hu0 : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg _) (by positivity)) hu.le
  let o : Fin r := Classical.arbitrary _
  have diam : 0 ≤ siteDiameter p := (sqrt_nonneg _).trans (length_le_siteDiameter p o o)
  have dpos : 0 < Fintype.card (∀ i, D i) := by
    let a := fun k => Classical.choice (Fintype.card_pos_iff.mp (ha k))
    exact Fintype.card_pos_iff.mpr ⟨fun i => (read i).symm (fun k _ => a k)⟩
  have logs : 0 ≤ log (Fintype.card (∀ i, D i)) / log 2 :=
    div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card (∀ i, D i) from dpos))) (log_nonneg (by norm_num))
  have ent := patternEntropy_nonneg (x := min (l+u) (2/3))
    ⟨le_min (by positivity) (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
  have hB : 0 ≤ B := add_nonneg (add_nonneg hM (mul_nonneg (add_nonneg hl0 hu0)
    (mul_nonneg diam logs))) (mul_nonneg tree.nonneg ent)
  let C := ∑ a, ((P 0 a).sites.card : ℝ) * r * Real.logb 2 (P 0 a).m
  let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C
  have dr : Tendsto rate atTop atTop :=
    (sweep_threshold_rates r b q ε l u C hq he hl hu).2.2.1
  have dh : Tendsto (fun R => (log (2 + (h R : ℝ)) / log 2) / N R) atTop (𝓝 0) :=
    by simpa only [h, N, Nat.cast_mul] using n50_dyadic_rate r b
  refine ⟨2*C₀+C₁,add_nonneg (mul_nonneg (by norm_num) hc) hc₁,?_⟩
  intro δ hδ
  obtain ⟨T,_,_,meshTree,_,charge,_⟩ := n50_fixed_mesh P (fun a => (P 0 a).sites)
    (fun a => (P 0 a).m) sites dims ne g hg p origin δ hδ
  let cost := fun R => (N R : ℝ)*B + 2*δ*(C₀*(R:ℝ)^(r+2)) + n50Charge r T R
  have sq : unitTerminalSequence n6CompleteTargets H origin hδ N h rate cost C₀ := by
    refine ⟨latticeScale_strictMono r,latticeScale_atTop r,dr,dh,?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ),dr.eventually (eventually_gt_atTop 0)]
      with R hR hrate
    refine ⟨hR,?_⟩
    let c := originalPortChoice R e.toEmbedding support A ha hs g hg
    let a := originalMatrixEquiv R e.toEmbedding support A ha D read c
    have hY (z : ∀ i, D i) : latticeCellMatrix c (a z).1 (a z).2 = (Y z : ℂ) :=
      originalMatrix R e.toEmbedding support A ha D read c z
    have mb := mass R hR (P R) (sites R) (dims R)
    rw [(n50_counts r R hR).2,Nat.cast_pow] at mb
    have zbound : geodesicLogBound p (latticeSiteAlphabet (P R))
        (latticeCellArray c (probeOriginal c a Z)) M :=
      n50_apply_original e.toEmbedding support A ha D read c p hp Z hM hz
    have maj (t : GridProfile r R l u) :
        (N R : ℝ) * (M + (l+u)*(siteDiameter p *
          (log (Fintype.card (∀ i, latticeSiteAlphabet (P R) i)) / log 2)) +
          L * patternEntropy (gridCorrection r R l u t)) ≤ (N R : ℝ)*B := by
      have card : Fintype.card (∀ i, latticeSiteAlphabet (P R) i) = Fintype.card (∀ i, D i) :=
        Fintype.card_congr (originalEquiv R e.toEmbedding support A ha D read).symm
      rw [card]
      obtain ⟨hx,hxu⟩ := gridValid r R l u hR t
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (n50_max119 _ _ hx hxu) tree.nonneg)) (Nat.cast_nonneg _)
    exact n50_apply_sample P c (probeOriginal c a (Y-Z-G)) (probeOriginal c a Z)
      (probeOriginal c a G) b q ε l u hR (probeOriginal_split c a Y Z G hY)
      (probeOriginal_error c a Y Z G hY) hq hu hl (probeOriginal_den c a Z b hZ)
      (probeOriginal_divisible c a G q hG) extension comparison p o j x hj tree hM
      zbound origin hδ hc meshTree mb H ((N R : ℝ)*B)
      (mul_nonneg (Nat.cast_nonneg _) hB) maj
      (show 0 < rate R * N R from mul_pos hrate (Nat.cast_pos.mpr (pow_pos hR _)))
  obtain ⟨loss,small,bound⟩ := n50_apply_terminal_flux extension comparison boundary
    P p origin star hδ H meas
    (directionWalls_ne_zero p hp) H.sameStar N h rate cost C₀ sq
  refine ⟨fun R => n50Charge r T R + loss R,?_,?_⟩
  · simp only [N,Nat.cast_pow] at small
    simpa only [add_div,add_zero] using charge.add small
  filter_upwards [bound,mesh δ hδ,eventually_gt_atTop (0 : ℕ)] with R bd hm hR
  have err := hm.2
  rw [(n50_counts r R hR).2,Nat.cast_pow,weight,
    chamberLegFlux_eq P p origin star δ R (sites R) (dims R)] at err
  have low := (abs_le.mp err).1
  simp only [cost,N,Nat.cast_pow] at bd
  exact n50_apply_end low bd

#print axioms n50_apply
end
end Q484.Spectral
