import Q484.SignedFull.SplitLocalizedOrbit
import Q484.SignedFull.UniformDirectedBound
import Q484.SignedFull.ActualDirectedBound
import Q484.SignedFull.ActualSideFloor
import Q484.SignedFull.SizedOrbit
namespace Q484.TraceNext.Split
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 26000000
set_option maxRecDepth 16384
set_option quotPrecheck false

open Q484.MovingCompare

open Q484.CompareFull Q484.Quant Q484.Spectral

/-- Transport the directional box estimate to the original alphabet and retain the two padding dimensions. -/
theorem uniformLocalizedPrice {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {η E z Cside C₁ c : ℝ}
    (ha₀ : 0 < exponent d k₁) (hη : 0 < η) (hz : 21 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hsideCost : 0 ≤ Cside) (hC : 0 ≤ C₁) (hc : 0 < c) (hCz : C₁ ≤ z) (loss : ℝ) :
    ∀ᶠ i in atTop,
    ∀ {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
      [Algebra F K] [IsScalarTower ℚ F K] (τ : K →ₐ[ℚ] ℂ) (γ : K ≃ₐ[F] K),
    let m := seq i
    let R₁ := smoothR m
    let R₀ := 2*R₁
    let R := ⌈R₀⌉₊
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    let N := m^k₁
    let D₁ := ⌊deg i⌋₊
    ∀ {Ξ : Type} [Nonempty β] [NeZero N] (S₀ : AddSubgroup ((α → Fin d) → ZMod N))
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) (target : Option ℝ) (power : ℕ),
    let S := relabelGroup g S₀
    let P := (m:ℝ)*(deg i)^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R₁)) (fun _ => x)
    let δ := x+y
    let bound := (2:ℝ)^(Q*R₁^E)
    let noise := bound*δ+z'
    let W₀ := (α × β → JetIndex d J₀)
    let S₁ := allSelections α (β × Fin d)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    ∀ (direction : (α → Fin d) → ℂ) (H : ℝ)
    (W : Submodule ℚ ((α → Fin d) → ℚ)) (hw : satisfies S (deg i) η W)
    (hdist : Metric.infDist (WithLp.toLp 2 (direction))
      (complexSpace W : Set (EuclideanSpace ℂ (α → Fin d))) ≤ x)
    (htarget : ∀ g, ‖direction g‖ + δ ≤ H)
    (hsmall : H ≤ 2^m)
    (p : ((P₁ → ZMod N) × W₀) × I₁) (j₀ : ↥F₁)
    (hJ₀ : 0 < J₀)
    (hP : ((N:ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^(R₀^z))
    (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    (hsize₀ : 4*R^3*Fintype.card (α × β)*d*(J+(F₁).card*(m-1)) ≤ J₀)
    {b₁ H₁ v a : ℝ} (hb₁ : 1 ≤ b₁) (hpow : (m:ℝ)^power ≤ b₁)
    (hH₁ : 0 ≤ H₁)
    (hr₁ : 1 + d * (b₁ * (N + (N : ℝ) * J₀)) ≤ Real.exp H₁)
    (hvol : ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G],
      (∀ r : α × β, Nonempty (G ≃ (Fin d → ZMod N))) →
      let Ω₂ := T₁ × Y₁ × (α × β → JetIndex d J₀ × G)
      let X₀ := Y₁ × ((T₁ × (α × β → G)) × W₀)
      (Fintype.card Ω₂:ℝ) *
        (Real.exp (J₀ * H₁) ^ Fintype.card (α × β) * globalProperEntryBound α β d m J b₁) ≤ v ∧
      (Fintype.card Ω₂:ℝ) *
        (globalProperEntryBound α β d m J b₁ * simplexLoss d J₀ b₁ ^ Fintype.card (α × β)) ≤ a ∧
      (Fintype.card X₀ : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (hR₀ : 12 ≤ R₀) (hv₀ : 0 ≤ v) (hb : 0 ≤ (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H)) (ha : 0 ≤ a)
    (uv : v ≤ 2^((m:ℝ)*R₀^z)) (ub : (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H) ≤ 2^((m:ℝ)*R₀^z)) (ua : a ≤ 2^((m:ℝ)*R₀^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R₀^z))
    (hj : (J:ℝ) ≤ m*R₀^z) (hf : ((F₁).card:ℝ) ≤ R₀^z)

    (hB' : ∀ B : ℕ, (B:ℝ) ≤ P*R₁^Cside → ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z))
    (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ)) (ht : 12 ≤ R₀^z)
    {I : Type} [Fintype I] [DecidableEq I] {letters₀ : Ξ → Matrix I I K}
    {height total modulus steps : ℕ}
    (hlocal : Q484.CompareFull.Split.LocalizedLetters (deg i) E target power loss Cside C₁ S₀ g direction
      (orbitEmbedding τ γ).toRingHom I letters₀ height total modulus steps)
    {n' s' : ℕ} (t : ℝ) (digits : Fin (n'*s') × Bool → ℤ → List Ξ),
    orbitGoal τ γ t digits (stationPrice R₁ ((2:ℝ)^(P*R₁^(3*(2*z)+1)))
      (fun H' _ _ _ ca ci ch U V size err => ch = H' ∧ 0 ≤ U ∧ U = V ∧ U ≤ (2:ℝ)^((m:ℝ)^10) ∧
        size = max 1 ((2:ℝ)^(P*R₀^(2*(z+1)+1))) + noise ∧ err = noise ∧
        ∃ (w c₀ b : ℕ) (v : Fin w → Fin n → ℤ),
          let q := sideMultiplier (fun j => ‖v j‖) D₁ (2*a₀*k₁) η
          0 < w ∧ w ≤ n ∧ 0 < b ∧ b ≤ m ∧ c₀*N^w*b = N^n ∧
          (∀ j, v j ≠ 0) ∧
          (D₁:ℝ)^(η+2*a₀*k₁*(w:ℝ)) * (∏ j, ‖v j‖) ≤ (b:ℝ) ∧
          ca = (c₀*N^w*(∏ j, q j))^F₁.card ∧ ci = (tileRows b (∏ j, q j))^F₁.card))
      I letters₀ height total modulus steps := by
  filter_upwards [uniformDirectedBound hm hdeg hr hlg hk hdim₀ ha₀ hη hz hE
    (show 0 ≤ Cside+2*exponent d k₁ by positivity) hc, stationRankBudget hm loss,
    actualOrbitToleranceTail hm hdeg ha₀ (show 0 ≤ E by linarith),
    hdeg.eventually (eventually_ge_atTop 2)] with i price rank ht₀ hdeg₂
  intro K F _ _ _ _ _ _ τ γ m R₁ R₀ R α a₀ n J J₀ count β k N D₁ Ξ _ _ S₀ g target power S P Q x y z' δ bound noise
    W₀ S₁ P₁ F₁ I₁ Y₁ T₁ direction H W hw hdist htarget hsmall p j₀ hJ₀ hP hR hJ hd budget hsize₀
    b₁ H₁ v a hb₁ hpow hH₁ hr₁ hvol hR₀ hv₀ hb ha uv ub ua hs hκ hH hH' hj hf hB' hpoly ht
    I _ _ letters₀ height total modulus steps hlocal n' s' t digits
  refine Q484.CompareFull.Split.LocalizedLetters.orbit τ γ t digits _ hlocal R (noise/2) (smoothR_pos m) rank (ht₀ target) ?_
  unfold Q484.CompareFull.Split.NormalizedOrbitInput
  intro _ _ _ _ _ _ _ _ _ _ G _ _ _ _ _ s _ _ _ _ _ _ _ X₀
    letters Z hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB
    q' hq χ hχ enum hside l₀ hsign Cell cell mat hdiam hcell hmat left right H₀ total' steps'
  obtain ⟨hv₁,ha₁,hX⟩ := hvol (G := G) (fun r => ⟨Equiv.ofBijective (q' r) (hq r)⟩)
  have hR₁ : 1 ≤ R₁ := by unfold R₀ at hR₀; linarith
  have hd₁ := (actualSideFloor (Nat.cast_nonneg m) hdeg₂ hR₁ ha₀.le hsideCost le_rfl).1
  obtain ⟨_,hd₂,hd₃⟩ := actualSideFloor (Nat.cast_nonneg m) hdeg₂ hR₁ ha₀.le hC hCz
  exact price τ γ S s target letters hindex p j₀ shift reg M₀ D' hDM h H W hw
    (by rw [hem]; exact hdist) (by rw [hem]; exact htarget) hsmall e hJ₀ B hB hP hR hJ hd budget
    q' hq χ hχ hsize₀ hb₁ (fun r j l => (hM r j l).trans hpow) (fun r j l => (hD r j l).trans hpow)
    hH₁ hr₁ hv₁ ha₁ hR₀ hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf (hB' B hside) enum
    (hside.trans hd₁) hpoly l₀ hsign ht cell mat hdiam hcell
    ⟨hd₂, fun l i j => (hmat l i j).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hd₃)⟩
    left right t digits

#print axioms uniformLocalizedPrice
end Q484.TraceNext.Split

