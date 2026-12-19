import Q484.ReceivingFull.MixedCoord
import Q484.Local.DiscOffsetSeries
import Q484.Local.DiscRowControl

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Local Q484.Main Q484.Geometry Q484.Readout Q484.Division Q484.Spread Q484.TangentBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem mixedRowControl {K F L : Type} [Field K] [Algebra K ℂ] [Field F] [CharZero F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n : ℕ} {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (σ : F →ₐ[K] L)
    (X : E.ambientPoints F)
    (row : rowBound E C.U C.coord H (receivingPoints E σ X)) :
    ∃ hx : X.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U, discSectionSeries E C D σ ep H δ X hx := by
  obtain ⟨hx,hb⟩ := row_section C σ X row
  exact ⟨hx, ctrl D hD τ X hx σ hb⟩

theorem mixedOffsetSeries {K F L T : Type} [Field K] [Field F] [Algebra K F]
    [NontriviallyNormedField L] [Algebra K L] [CompleteSpace L]
    {A : AbelianVariety K} {n l dim : ℕ}
    (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (E : VectorExtension A) {base : fieldSource K ⟶ E.total}
    {ρ : Type} [Fintype ρ] (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (σ : F →ₐ[K] L) (ep : (Fin n → L) → E.ambientPoints L)
    (X Y : Option (Fin dim) → E.ambientPoints F)
    (hx : mixedKeep C X) (hy : mixedKeep C Y)
    (a : L) (v : Fin dim → L)
    (zero : ep 0 = 0)
    (marked : receivingPoints E σ (X none) =
      receivingPoints E σ (Y none) + ep (fun i => a * v (e.symm (.inl i))))
    (fixed : ∀ c, X (some c) = Y (some c))
    {H δ : ℝ} (hd : 0 < δ) (ha : ‖a‖ ≤ 1) (hv : ∀ u, ‖v u‖ ≤ δ/2)
    (add : ∀ s t : Fin n → L, ‖s‖ ≤ δ → ‖t‖ ≤ δ → ep (s + t) = ep s + ep t)
    (h₁ : ∀ j, discSectionSeries E C D σ ep H δ (X j) (hx j))
    (h₂ : ∀ j, discSectionSeries E C D σ ep H δ (Y j) (hy j))
    (ξ : Fin l → L) (hξ : ‖ξ‖ ≤ δ/2) (j : Option (Fin dim)) (t : ρ) :
    ∃ z : L,
      HasSum (fun k => σ (sectionJet C D (X j) (hx j) (C.coord t) k) *
        ∏ u, ξ (mixedBlock e h j u) ^ k u) z ∧
      HasSum (fun k => σ (sectionJet C D (Y j) (hy j) (C.coord t) k) *
        ∏ u, (ξ + discOffset h a v) (mixedBlock e h j u) ^ k u) z := by
  let s := fun j u => ξ (mixedBlock e h j u)
  let w := fun j u => discOffset h a v (mixedBlock e h j u)
  have hs (r) : ‖s r‖ ≤ δ/2 :=
    (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr
      (fun u => (norm_le_pi_norm ξ (mixedBlock e h r u)).trans hξ)
  have hw (r) : ‖w r‖ ≤ δ/2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hd).le).mpr ?_
    intro u
    change ‖discOffset h a v (shiftBlock h r (e.symm (.inl u)))‖ ≤ δ/2
    rw [discOffset_block]
    split
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (hv _)
    · simpa only [norm_zero] using (half_pos hd).le
  have hsum : ‖s j + w j‖ ≤ δ :=
    (norm_add_le _ _).trans ((add_le_add (hs j) (hw j)).trans_eq (add_halves δ))
  have base_eq : receivingPoints E σ (X j) = receivingPoints E σ (Y j) + ep (w j) := by
    change _ = _ + ep (fun u => discOffset h a v (shiftBlock h j (e.symm (.inl u))))
    cases j with
    | none => simpa only [discOffset_block, ↓reduceIte] using marked
    | some c =>
      simp only [fixed c, discOffset_block, reduceCtorEq, ↓reduceIte]
      change receivingPoints E σ (Y (some c)) = receivingPoints E σ (Y (some c)) + ep 0
      rw [zero, add_zero]
  have he : receivingPoints E σ (X j) + ep (s j) =
      receivingPoints E σ (Y j) + ep (s j + w j) := by
    rw [base_eq, add (s j) (w j) ((hs j).trans (half_lt_self hd).le)
      ((hw j).trans (half_lt_self hd).le)]
    abel
  obtain ⟨hm₁,b₁⟩ := h₁ j
  obtain ⟨hm₂,b₂⟩ := h₂ j
  have hsj := (hs j).trans (half_lt_self hd).le
  obtain ⟨sm₁,eq₁⟩ := (b₁ t).2 (s j) hsj
  obtain ⟨sm₂,eq₂⟩ := (b₂ t).2 (s j + w j) hsum
  have same (p q : E.ambientPoints L) (hp : p.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U)
      (hq : q.toMul.left (⊥ : PrimeSpectrum L) ∈ C.U) (e : p = q) :
      sectionValue C.U (C.coord t) p.toMul.left hp =
        sectionValue C.U (C.coord t) q.toMul.left hq := by subst q; rfl
  have eq := same _ _ (hm₁ (s j) hsj) (hm₂ (s j + w j) hsum) he
  rw [eq₁, eq₂] at eq
  have second := sm₂.of_norm.hasSum
  rw [← eq] at second
  exact ⟨_, sm₁.of_norm.hasSum, second⟩

end Q484.ReceivingFull
