import JPhysicalBoundary
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.Local Q484.Division NumberField
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter

open Q484.Compression Q484.Main Q484.Corners Q484.Stopping
theorem u23_register_trace {J : Type} [Fintype J] (Y G Zpre rounded : J → ℝ)
    (v : EuclideanSpace ℂ J) (hv : v = traceVector Zpre) (u : ℝ)
    (herr : frob (Y - G - Zpre) ≤ (2 : ℝ)^(-(u^380))) :
    frob (Y - rounded - G) ≤ (2 : ℝ)^(-(u^380)) + (2 : ℝ)^(-(u^390)) +
      ‖v - traceVector rounded‖ := by
  have hs : traceVector (Y - rounded - G) =
      traceVector (Y - G - Zpre) + (traceVector Zpre - traceVector rounded) := by
    ext j
    simp [traceVector]
    <;> ring
  rw [← traceVector_norm, hs, hv]
  refine (norm_add_le _ _).trans (add_le_add (show ‖traceVector (Y - G - Zpre)‖ ≤ (2 : ℝ)^(-(u^380)) + (2 : ℝ)^(-(u^390)) from ?_) le_rfl)
  rw [traceVector_norm]
  exact herr.trans (le_add_of_nonneg_right (by positivity))
theorem u23_registers
    {seq D : ℕ → ℕ} (paper : PaperScale seq D) {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℕ) :
    ∀ᶠ i in atTop,
    let stage := auxU k (seq i)
    let t := stage^100
    let q := upperQ a (seq i) (D i)

    let digits : ℕ := 2^stage
    let B := (2:ℝ)^((seq i)^C)
    let u := (stage : ℝ)
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L] [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H] (A ρ m n N ℓ : ℕ)
    (hs : 0 < m*ℓ) (hu : 40 ≤ (stage : ℝ))
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, InjectivePlacementN6 T)
    (plane : Q484.HeightFull.N6Plane) (complete : Set ImageTarget)
    (extend : ∀ T ∈ complete, ∀ (S : Type) [Fintype S] (q : S → T.Y),
      ∃ U ∈ targets, ∃ p : S → U.Y,
        (∀ i j, U.dist (p i) (p j) = T.dist (q i) (q j)) ∧
        ∀ (D : S → Type) (fin : ∀ i, Fintype (D i)) (V : (∀ i, D i) → ℂ),
          V ≠ 0 → @ImageTarget.cost U S _ p D fin V = @ImageTarget.cost T S _ q D fin V)
    (cat : ∀ T ∈ targets, ∃ _m : MetricSpace T.Y, CompleteSpace T.Y ∧ Nonempty T.Y ∧
      (∀ u v, T.dist u v = dist u v) ∧
      ∀ u v : T.Y, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ w : T.Y, ∀ a : T.Y,
        dist w a ^ 2 ≤ (1-t)*dist u a ^ 2 + t*dist v a ^ 2 - t*(1-t)*dist u v ^ 2) (terminal : n6BoundaryIntegral complete)
    {X : Type} [Fintype X] (y : ℝ)
    (physical : PhysicalWordSizes (Fintype.card I) X H m N ℓ stage y)
    (active : A = uniformActive (N^m) (Fintype.card I) (stage*((waveIndices y).card+1)))
    (core : n = Fintype.card H)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((stage : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^m ≤ 2^(stage/2))
    (budget : ℝ) (hC : 1 ≤ budget) (hB : budget + 2 / (2 : ℝ)^digits ≤ B)
    (hd : budget ≤ 2^digits)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)
    (stable : ∀ v ∈ places, ∀ i τ, good v i τ → good v i (conjEmbedding τ))
    (hy : ∀ v i τ a b, Y v i (conjEmbedding τ) a b = star (Y v i τ a b))
    (model : ∀ v ∈ places, ∀ i τ, good v i τ →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i τ))
    (scale radius β γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    ,
    Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) →
    let d := Fintype.card (sliceData n m N ℓ)
    let coord := stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead
    let reference := identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t
    ∀ (lift : Ideal (𝓞 F) → L → F) (G Zpre : _ → ℝ),
      (∀ j, ∃ z : ℤ, G j = 2 ^ q * (z : ℝ)) →
      (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
        ‖σ (lift v i)‖ ≤ (2 : ℝ) ^ (scale * radius^(β + γ + 2))) →
      (∑ v ∈ places, ∑ i : L, ∑ σ ∈ Finset.univ.filter (good v i),
        σ (lift v i) • sampleTensorFrob coord t (fun ab => Y v i σ ab.1 ab.2)) = traceVector Zpre →
      frob (reference - G - Zpre) ≤ (2 : ℝ)^(-(u^380)) → False := by
  filter_upwards [physical_boundary_paper_obstructionN6 paper hk ha C] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal X fX y physical active core
  intro hwidth hn hN hgrid budget hC hB hd good places ne Y stable hy model scale radius β γ hw hw2 hcard d coord reference lift G Zpre hG hl hv herr
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete extend cat terminal (X := X) y physical active core hwidth hn hN hgrid budget hC hB hd good places Y stable hy model scale radius β γ hw hw2 ((2:ℝ)^(-(u^380))) le_rfl hcard ?_
  exact ⟨lift,G,hl,hG,fun rounded => u23_register_trace reference G Zpre rounded _ hv u herr⟩
end Q484.Unnumbered20
