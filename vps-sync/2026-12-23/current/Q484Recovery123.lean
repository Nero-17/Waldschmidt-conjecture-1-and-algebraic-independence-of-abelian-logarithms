import N4Complex
import Q484Recovery123Cond

open Filter Q484.MovingCompare Q484.Scales
namespace Q484.Unnumbered20
open Q484.Local Q484.Division NumberField Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Perimeter Q484.Compression Q484.Main Q484.Corners Q484.Stopping
open Q484.Unnumbered Asymptotics
open scoped NumberField Classical Matrix.Norms.Frobenius
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

/-- Each selected orbit has an orientation in the original list of chains.
The two errors use the same algebraic sample and conjugate chain entries. -/
theorem recovery123Orbits {F I : Type} [Field F] [NumberField F] [Fintype I]
    (i₀ : I) (σ₀ : F →ₐ[ℚ] ℂ) (imaginary : ∀ σ : F →ₐ[ℚ] ℂ, conjEmbedding σ ≠ σ)
    (reps : Finset (F →ₐ[ℚ] ℂ)) (sep : ∀ σ ∈ reps, conjEmbedding σ ∉ reps)
    (other : ∀ σ ∈ reps, σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀)
    (D a ε : ℝ) (x : I → F) (Y : (F →ₐ[ℚ] ℂ) → I → ℂ)
    (weight : D ^ (-a) ≤ ∑ _σ ∈ reps, (2 : ℝ) / (Module.finrank ℚ F : ℝ))
    (err : ∀ σ ∈ reps, ∑ i, ‖σ (x i) - Y σ i‖ ^ 2 ≤ ε ^ 2)
    (chain : (F →ₐ[ℚ] ℂ) → Prop) (models : ∀ σ ∈ reps, chain σ) :
    ∃ s : Finset (F →ₐ[ℚ] ℂ),
      (∀ σ ∈ s, conjEmbedding σ ∉ s) ∧
      D ^ (-a) ≤ (∑ _σ ∈ s, (2 : ℝ) / (Module.finrank ℚ F : ℝ)) ∧
      (∀ σ ∈ s, ∃ τ ∈ reps, (τ = σ ∨ τ = conjEmbedding σ) ∧
        τ ≠ σ₀ ∧ τ ≠ conjEmbedding σ₀ ∧
        conjEmbedding τ ≠ σ₀ ∧ conjEmbedding τ ≠ conjEmbedding σ₀ ∧
        chain τ ∧ (∑ i, ‖τ (x i) - Y τ i‖ ^ 2) ≤ ε ^ 2 ∧
        (∑ i, ‖conjEmbedding τ (x i) - star (Y τ i)‖ ^ 2) ≤ ε ^ 2) := by
  have pos : 0 < (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hw : D ^ (-a) * (Module.finrank ℚ F : ℝ) ≤
      ((Finset.univ.filter (represented reps)).card : ℝ) := by
    rw [represented_card reps sep,Nat.cast_mul,Nat.cast_ofNat]
    rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm (reps.card : ℝ)] at weight
    exact (le_div_iff₀ pos).mp weight
  have away (σ) (hg : represented reps σ) : σ ≠ σ₀ ∧ σ ≠ conjEmbedding σ₀ := by
    rcases hg with h | h
    · exact other σ h
    · constructor
      · rintro rfl
        exact (other _ h).2 rfl
      · intro e
        rw [e,conjEmbedding_twice] at h
        exact (other _ h).1 rfl
  let Z := fun (σ : F →ₐ[ℚ] ℂ) (i : I) =>
    if σ ∈ reps then Y σ i else star (Y (conjEmbedding σ) i)
  -- The conditional interface uses a total family. Keep its unused values
  -- outside the finite image so every returned chain identifies a valid orbit.
  obtain ⟨b,hb⟩ := (Set.finite_range (fun σ => Z σ i₀)).exists_notMem
  let W := fun σ => if represented reps σ then Z σ else fun _ : I => b
  let valid := fun z : I → ℂ => ∃ σ, represented reps σ ∧ z = Z σ ∧
    (∀ τ ∈ reps, (τ = σ ∨ τ = conjEmbedding σ) → chain τ)
  have fit (σ) (hg : represented reps σ) :
      ∑ i, ‖σ (x i) - W σ i‖ ^ 2 ≤ ε ^ 2 := by
    simp only [W,if_pos hg]
    by_cases h : σ ∈ reps
    · simpa only [Z,if_pos h] using err σ h
    · have hh : conjEmbedding σ ∈ reps := Or.resolve_left hg h
      have dual := conjugateSamplePrecision (conjEmbedding σ) x (Y (conjEmbedding σ)) ε
        (err _ hh)
      simpa only [Z,if_neg h,conjEmbedding_twice] using dual
  have validW (σ) (hg : represented reps σ) : valid (W σ) :=
    ⟨σ,hg,if_pos hg,fun τ hτ _ => models τ hτ⟩
  obtain ⟨s,dis,count,chosen⟩ := recovery123Cond σ₀ (represented reps)
    (fun σ _ => imaginary σ) away D a ε x W hw fit valid validW
  refine ⟨s,?_,?_,?_⟩
  · intro σ hσ h
    exact Finset.disjoint_left.mp dis h (Finset.mem_image.mpr ⟨σ,hσ,rfl⟩)
  · rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm (s.card : ℝ)]
    exact (le_div_iff₀ pos).mpr count
  · intro σ hσ
    obtain ⟨ρ,dir,_,_,_,_,⟨ν,_,eq,_⟩,_⟩ := chosen σ hσ
    have hr : represented reps ρ := by
      by_contra hn
      apply hb
      refine ⟨ν,?_⟩
      have outside : W ρ = fun _ : I => b := if_neg hn
      exact congrFun (eq.symm.trans outside) i₀
    have hs : represented reps σ := by
      rcases dir with rfl | hd
      · exact hr
      · rw [hd] at hr
        simpa only [conjEmbedding_twice] using represented_stable reps _ hr
    have pick : ∃ τ ∈ reps, τ = σ ∨ τ = conjEmbedding σ := by
      rcases hs with h | h
      · exact ⟨σ,h,Or.inl rfl⟩
      · exact ⟨_,h,Or.inr rfl⟩
    obtain ⟨τ,ht,hd⟩ := pick
    have ha := away (conjEmbedding τ) (represented_stable reps τ (Or.inl ht))
    exact ⟨τ,ht,hd,(other τ ht).1,(other τ ht).2,ha.1,ha.2,models τ ht,err τ ht,
      conjugateSamplePrecision τ x (Y τ) ε (err τ ht)⟩

theorem recovery123 {M D : ℕ → ℕ} (paper : PaperScale M D)
    {k : ℕ} (hk : 0 < k) {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (e : ℕ) (C : ℝ)
    (ext : n6InjectiveExtension)
    (priced : n6PricedBoundary n6CompleteTargets)
    (flat : ∃ T ∈ n6CompleteTargets, ∃ f : ℝ × ℝ → T.Y,
      ∀ x y, T.dist (f x) (f y) = cartesianLength x y)
    (power : ℕ) (slack fraction gain : ℕ → ℝ)
    (hs : slack =o[atTop] (fun i => 1 / (auxU k (M i):ℝ)^201))
    (hf : fraction =o[atTop] (fun i => ((auxU k (M i):ℝ)^500)⁻¹))
    (hg : Tendsto gain atTop atTop) :
    ∀ᶠ j in atTop, n4ComplexAt M D k α e C power slack fraction gain j := by
  filter_upwards [n4Complex paper hk ha ha1 e C ext priced flat power slack fraction gain hs hf hg]
    with j hj
  unfold n4ComplexAt at hj ⊢
  try dsimp only at hj ⊢
  intro F instF nf m n N ℓ hfield hdim0 hwidth fw samples G hG clear H height
    σ₀ imaginary approx reps hsep other weight hOrig core rep copies rank hdims shape Y err model
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp hdim0
  let w : sliceWords m ℓ := fun _ => false
  let i₀ : SliceSlot n m N ℓ := ((w,(d,w)),(d,w))
  let ε := (2 : ℝ)^(-precision α (M j) (D j))
  let x := fun i : SliceSlot n m N ℓ => samples i.1 i.2
  let y := fun (σ : F →ₐ[ℚ] ℂ) (i : SliceSlot n m N ℓ) => Y σ i.1 i.2
  have fit (σ) (hσ : σ ∈ reps) : ∑ i, ‖σ (x i) - y σ i‖ ^ 2 ≤ ε ^ 2 := by
    have h := err σ hσ
    rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow] at h
    rw [Fintype.sum_prod_type]
    simpa only [x,y,ε,Real.rpow_two,Matrix.sub_apply,Matrix.map_apply] using
      (Real.sqrt_le_iff.mp h).2
  let chain := fun σ => RawModel (Fin (core σ)) (Fin (rep σ)) n m N ℓ
    (copies σ) (rank σ) ((2:ℝ)^(M j ^ power)) 0 (Y σ)
  obtain ⟨s,sep,hw,chosen⟩ := recovery123Orbits i₀ σ₀ imaginary reps hsep other
    (D j : ℝ) α ε x y weight fit chain model
  have sub : Finset.univ.filter (represented s) ⊆ Finset.univ.filter (represented reps) := by
    have incl (σ) (hσ : σ ∈ s) : represented reps σ := by
      obtain ⟨τ,ht,dir,_⟩ := chosen σ hσ
      rcases dir with rfl | h
      · exact Or.inl ht
      · exact Or.inr (by rw [← h]; exact ht)
    intro σ hσ
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases (Finset.mem_filter.mp hσ).2 with h | h
    · exact incl σ h
    · simpa only [conjEmbedding_twice] using represented_stable reps _ (incl _ h)
  have card := Finset.card_le_card sub
  rw [represented_card s sep,represented_card reps hsep] at card
  have le : (s.card : ℝ) ≤ reps.card := by exact_mod_cast (show s.card ≤ reps.card by omega)
  have hw' : (D j : ℝ)^(-α) ≤ ∑ _σ ∈ reps, (2 : ℝ) / (Module.finrank ℚ F : ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul] at hw ⊢
    exact hw.trans (mul_le_mul_of_nonneg_right le (by positivity))
  exact hj F m n N ℓ hfield hdim0 hwidth fw samples G hG clear H height
    σ₀ imaginary approx reps hsep other hw' hOrig core rep copies rank hdims shape Y err model

#print axioms recovery123Orbits
#print axioms recovery123
end Q484.Unnumbered20
