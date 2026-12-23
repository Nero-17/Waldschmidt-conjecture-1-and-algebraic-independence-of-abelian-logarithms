import N10SampleFiveCosts
import Q484.ExtensionsFull.Trace
import Q484.Local.MaximalDen

namespace Q484.TraceFull
open Q484.Scales Q484.Smooth Q484.ExtensionsFull Q484.Local Filter NumberField
open scoped NumberField Matrix.Norms.Frobenius Classical
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false

private theorem tensorEmb (F : Type) [Field F] [NumberField F] :
    (Finset.univ : Finset (F →ₐ[ℚ] ℂ)).Nonempty := by
  rw [← Finset.card_pos, Finset.card_univ, AlgHom.card]
  exact Module.finrank_pos

-- N10Den → N10Joint: specialize places, L and reps before supplying the actual
-- samples. Replace den, hn, hc, hb, ha by the original construction and its
-- proofs. Use d, cd and ad for den, clear and height, retaining hH and ht.
-- G is only for simultaneous integrality. No cost estimate uses G.
theorem n10CanonicalTensorDen {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k)
    (e : ℕ) (B E A : ℝ) (hE : 0 ≤ E) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ n in atTop,
    ∀ (F : Type) [Field F] [NumberField F] (places : Finset (Ideal (𝓞 F)))
      (L : Type) [Fintype L] (_reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
      (r w N s q t : ℕ) (P H : ℝ),
      let U := Fin 3 → Fin (w*s) → Fin 2
      let V := Fin 2 → Fin (Fintype.card (Q484.Smooth.sliceData r w N s))
      Nonempty V →
      (m n:ℝ) ≤ P → (q:ℝ) ≤ P → t ≤ (auxU k (m n))^100 →
      H ≤ P * smoothR (m n)^E →
      (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ B*(m n:ℝ)^e →
      Fintype.card (U × V) ≤ 2^(3*auxU k (m n)) → places.card ≤ Module.finrank ℚ F →
      (Fintype.card L:ℝ) ≤ (2:ℝ)^(A*(auxU k (m n):ℝ)) →
      ∀ (sample : Ideal (𝓞 F) → L → SliceArray r w N s F)
        (den : Ideal (𝓞 F) → L → Ideal (𝓞 F)),
      let X := fun v i => readMatrix (sample v i)
      let M : Ideal (𝓞 F) → L → Matrix U V F := fun v i => Matrix.of fun a b => X v i (a,b)
      let d := fun v i => maximalDen (X v i)
      let G := ∏ v ∈ places, ∏ i, d v i
      let c := fun (I : Ideal (𝓞 F)) => normalizedLogNorm I / Real.log 2
      let cost := fun v i (I : Ideal (𝓞 F)) =>
        (q:ℝ) + t * c I + Real.logb 2 (Module.finrank ℚ F : ℝ) +
        Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
        t * Real.logb 2 (2 + Finset.univ.sup' (tensorEmb F)
          (fun σ : F →ₐ[ℚ] ℂ => ‖(M v i).map σ‖)) +
        Real.logb 2 (2 + (Module.finrank ℚ F : ℝ)^2 * Fintype.card L)
      (∀ v ∈ places, ∀ i, den v i ≠ ⊥) →
      (∀ v ∈ places, ∀ i x, IdealClears (den v i) (X v i x)) →
      (∀ v ∈ places, ∀ i, c (den v i) ≤ H) →
      (∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) x, c (den v i) +
        Real.logb 2 (max 1 ‖σ (X v i x)‖) ≤ H) →
      G ≠ ⊥ ∧ ∀ v ∈ places, ∀ i,
        den v i ≤ d v i ∧ d v i ≠ ⊥ ∧ c (d v i) ≤ H ∧
        (∀ x, IdealClears (d v i) (X v i x)) ∧
        (∀ (σ : F →ₐ[ℚ] ℂ) x, c (d v i) + Real.logb 2 (max 1 ‖σ (X v i x)‖) ≤ H) ∧
        cost v i (d v i) ≤ cost v i (den v i) ∧
        cost v i (d v i) ≤ P * smoothR (m n) ^ (β - 1) ∧
        ∀ (p : ℕ) (z : Fin p → U × V),
          IdealClears (d v i ^ p) (∏ j, X v i (z j)) ∧
          IdealClears (G ^ p) (∏ j, X v i (z j)) := by
  obtain ⟨β,hβ,hs⟩ := n10SampleFiveCosts h hk e B E A hE
  refine ⟨β,hβ,?_⟩
  filter_upwards [hs] with n hcost
  intro F _ _ places L _ reps r w N s q t P H U V hV hp hq ht hH hf hu hv hl
    sample den X M d G c cost hn hc hb ha
  letI : Nonempty V := hV
  have nd : ∀ v ∈ places, ∀ i, d v i ≠ ⊥ :=
    fun v a i => maximalDen_ne_bot (hn v a i) (hc v a i)
  have cd : ∀ v i x, IdealClears (d v i) (X v i x) :=
    fun v i x => maximalDen_clears _ x
  have hd : ∀ v ∈ places, ∀ i, c (d v i) ≤ c (den v i) :=
    fun v a i => div_le_div_of_nonneg_right (maximalDen_logNorm_le (hn v a i) (hc v a i))
      (Real.log_nonneg (by norm_num))
  have ad := fun v (a : v ∈ places) i (σ : F →ₐ[ℚ] ℂ) x =>
    (show c (d v i) + Real.logb 2 (max 1 ‖σ (X v i x)‖) ≤ H from
      (add_le_add (hd v a i) le_rfl).trans (ha v a i σ x))
  have bd := fun v (a : v ∈ places) i => (hd v a i).trans (hb v a i)
  have budget := hcost U V L F places q t P H hp hq ht hH hf hu hv hl M d nd
    (fun v _ i a b => cd v i (a,b)) (fun v a i σ x y => ad v a i σ (x,y)) bd
  constructor
  · change (∏ v ∈ places, ∏ i, d v i) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun v a =>
      Finset.prod_ne_zero_iff.mpr fun i _ => nd v a i
  intro v a i
  refine ⟨le_maximalDen (hc v a i), nd v a i, bd v a i, cd v i, ad v a i,
    ?_, budget v a i, ?_⟩
  · dsimp only [cost]
    have hmul := mul_le_mul_of_nonneg_left (hd v a i) (Nat.cast_nonneg (α := ℝ) t)
    exact add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add le_rfl hmul) le_rfl) le_rfl) le_rfl) le_rfl
  · intro p z
    have hg : G ≤ d v i := Ideal.dvd_iff_le.mp
      (dvd_trans (Finset.dvd_prod_of_mem (d v) (Finset.mem_univ i))
        (Finset.dvd_prod_of_mem (fun u => ∏ j, d u j) a))
    exact ⟨idealClearsFinProduct _ (fun j => cd v i (z j)),
      idealClearsFinProduct _ (fun j => (cd v i (z j)).restrict hg)⟩

#print axioms n10CanonicalTensorDen
end Q484.TraceFull
