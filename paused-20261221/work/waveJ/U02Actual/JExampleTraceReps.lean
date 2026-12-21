import JGoodPhysical
open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.ExtensionsFull
open scoped NumberField
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical
set_option maxHeartbeats 9500000
set_option maxRecDepth 8192


open Q484.Perimeter

open Q484.Compression Q484.Main Q484.Corners Q484.Stopping
theorem exampleTraceRepsN6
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
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (places : Finset (Ideal (𝓞 F))) [Nonempty (↥places × L × (F →ₐ[ℚ] ℂ))]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n m N ℓ ℂ)

    (hy : ∀ v ∈ places, ∀ i τ, τ ∈ reps v i → ∀ a b, Y v i (conjEmbedding τ) a b = star (Y v i τ a b))
    (model : ∀ v ∈ places, ∀ i τ, τ ∈ reps v i ∪ (reps v i).image conjEmbedding →
      RegisterModel H I n m N ℓ A digits ρ B budget 0 (Y v i τ))
    (scale radius β γ : ℝ)
    (hw : (2 : ℝ)^(scale * radius^(β + γ + 2)) + 2 / (2 : ℝ)^digits ≤ B)
    (hw' : (2 : ℝ)^(scale * radius^(β + γ + 2)) ≤ 2^digits)
    (a₀ : ℝ), a₀ ≤ (2:ℝ)^(-(u^380)) →
    Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(stage^2) →
    let d := Fintype.card (sliceData n m N ℓ)
    TraceConclusion q t places scale radius β γ u a₀ (fun v i τ => τ ∈ reps v i ∪ (reps v i).image conjEmbedding)
      (stationRead (H := n) (m := m) (N := N) (s := ℓ) entryRead)
      (fun v i τ ab => Y v i τ ab.1 ab.2) (identityPower (m*ℓ) d t ∘ streamEntries (m*ℓ) d t) →
    False := by
  filter_upwards [good_physical_boundaryN6 paper hk ha C] with i source
  intro stage t q digits B u F L I H fF nf fL fI dI fH dH A ρ m n N ℓ hs hu targets data plane complete extend cat terminal X fX y physical active core
  intro hwidth hn hN hgrid budget hC hB hd reps places ne Y hy model scale radius β γ hw hw' a₀ ha₀ hcard d trace
  refine source (F:=F) (L:=L) (I:=I) (H:=H) A ρ m n N ℓ hs hu targets data plane complete
    extend cat terminal (X:=X) y physical active core hwidth hn hN hgrid budget hC hB hd
    (fun v j τ => τ ∈ reps v j ∪ (reps v j).image conjEmbedding)
    places Y ?_ ?_ model scale radius β γ hw hw' a₀ ha₀ hcard trace
  · intro v hv j τ hτ
    rcases Finset.mem_union.mp hτ with h | h
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨τ,h,rfl⟩))
    · obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp h
      rw [show conjEmbedding (conjEmbedding σ) = σ from conjEmbedding_involutive F σ]
      exact Finset.mem_union.mpr (.inl hσ)
  · intro v hv j τ hτ r s
    rcases Finset.mem_union.mp hτ with h | h
    · exact hy v hv j τ h r s
    · obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp h
      rw [show conjEmbedding (conjEmbedding σ) = σ from conjEmbedding_involutive F σ,
        hy v hv j σ hσ r s, star_star]
#print axioms exampleTraceRepsN6
end Q484.Unnumbered20
