import Q484.SignedFull.SingleJetBound
import Q484.HeightGrid.MarkedJet
import Q484.Division.IntegralNorm
import Q484.Division.ReceivePadic
namespace Q484.CompareFull
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.General Q484.PositiveSection
open scoped Classical NumberField
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

theorem naturalClearReceiveRows22 {K C : Type} [Field K] [NumberField K] [NormedField C]
    [IsUltrametricDist C] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] C]
    (φ : K →+* C) {D : ℕ} (hD : 0 < D) (z : K)
    (h : IdealClears (Ideal.span {(D : 𝓞 K)}) z) : ‖φ z‖ ≤ (D:ℝ) := by
  obtain ⟨b,hb⟩ := h _ (Ideal.subset_span (Set.mem_singleton (D : 𝓞 K)))
  have hi := Q484.Division.integral_norm_le_one φ b
  rw [← hb,map_mul,map_natCast,map_natCast,norm_mul,
    ← map_natCast (algebraMap ℚ_[p] C) D,norm_algebraMap'] at hi
  have hp₀ := hp.out.pos
  obtain ⟨j,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hD.ne' p hp.out.ne_one
  rw [Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,Padic.norm_p,
      Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hm),mul_one,
      inv_pow,inv_mul_le_iff₀ (by positivity : 0 < (p:ℝ)^j),mul_one] at hi
  have hm' : 1 ≤ m := by by_contra! h; exact hm (by rw [show m = 0 by omega]; exact dvd_zero _)
  exact hi.trans (by rw [Nat.cast_mul,Nat.cast_pow]; exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm'))

theorem pureJetRightReceiveRows22 {k d N : ℕ} [NeZero N] {β G K I J C : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Fintype (Col I J)]
    [NormedField C] [IsUltrametricDist C] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] C]
    (embed : K →+* C) (e : Fin d → Col I J)
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)))
    (L J₀ : ℕ) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] (m : ℕ)
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1) :
    let h₀ := fun j : Fin k → Fin d => pureCoordinates k (direction I J K) (e ∘ j)
    ∀ t a b, ‖embed (jetRight χ q full L J₀ (movingDirection β h₀) ζ P m t a b)‖ ≤
      ((Fintype.card (Fin k × β → G) * (L + full.card * (m-1)).factorial : ℕ) : ℝ) := by
  intro h₀
  have hd (i : Col I J) : direction I J K i = 0 ∨ direction I J K i = 1 := by
    cases i <;> simp [direction,rawFrame,Matrix.one_apply] <;> tauto
  have hh (j) : h₀ j = 0 ∨ h₀ j = 1 := by
    by_cases h : ∃ i, direction I J K ((e ∘ j) i) = 0
    · obtain ⟨i,hi⟩ := h
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ => (hd _).resolve_left fun hi => h ⟨i,hi⟩)
  have hv := movingDirectionEntry β h₀ (fun x => x = 0 ∨ x = 1) (.inl rfl) (.inr rfl) hh
  have hc := (jetDen (c₀:=1) (b:=1) χ q full L J₀ (movingDirection β h₀) ζ P m hχ hroot
    (by intro i j; rcases hv i j with h|h <;> simp [h])
    (by intro ψ i j; rcases hv i j with h|h <;> simp [h]) zero_le_one).1
  intro t a b
  apply naturalClearReceiveRows22 p embed (by positivity)
  simpa only [one_pow,mul_one] using hc t a b
#print axioms pureJetRightReceiveRows22
end Q484.CompareFull




