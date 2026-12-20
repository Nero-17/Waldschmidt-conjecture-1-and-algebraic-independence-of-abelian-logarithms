import Q484.SignedFull.DirectPsiRawManyFieldCost
import Q484.CrystalFull.JetHeightField
import Q484.SignedFull.DirectFinalJetIntegralInputs
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Readout NumberField
open scoped Classical NumberField
theorem rawPsiBase {I B : Type} [Fintype I] [Field B] [NumberField B]
    (g₂ : PsiAxis I → B) (t : I → B) (p : ℕ) [Fact p.Prime] :
    ∃ D : ℕ, 0 < D ∧ ∃ H : ℝ, 1 ≤ H ∧ ∀ {F : Type} [Field F] [NumberField F] (j : B →+* F),
      (IdealClears (Ideal.span {(D : 𝓞 F)}) (2:F)⁻¹ ∧
      (∀ a, IdealClears (Ideal.span {(D : 𝓞 F)}) (j (g₂ a)/2)) ∧
      (∀ i, IdealClears (Ideal.span {(D : 𝓞 F)}) (j (t i)))) ∧
      (∀ φ : F →+* ℂ, ‖φ (2:F)⁻¹‖ ≤ H ∧ (∀ a, ‖φ (j (g₂ a)/2)‖ ≤ H) ∧
        ∀ i, ‖φ (j (t i))‖ ≤ H) ∧
      ∀ {K : Type} [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
        (φ : F →+* K), ‖φ (2:F)⁻¹‖ ≤ H ∧ (∀ a, ‖φ (j (g₂ a)/2)‖ ≤ H) ∧
        ∀ i, ‖φ (j (t i))‖ ≤ H := by
  let A := Unit ⊕ (PsiAxis I ⊕ I)
  let x : A → B := Sum.elim (fun _ => (2:B)⁻¹) (Sum.elim (fun a => g₂ a/2) t)
  obtain ⟨D,hd,hx⟩ := jetField_clear x
  obtain ⟨T,hT⟩ := (Set.finite_range (fun a : (B →+* ℂ) × A => ‖a.1 (x a.2)‖)).bddAbove
  refine ⟨D,hd,max 1 (max T ‖(D:ℚ_[p])‖⁻¹),le_max_left _ _,?_⟩
  intro F _ _ j
  have parts (P : F → Prop) (h : ∀ a, P (j (x a))) :
      P (2:F)⁻¹ ∧ (∀ a, P (j (g₂ a)/2)) ∧ ∀ i, P (j (t i)) := by
    exact ⟨by simpa [x,map_ofNat] using h (.inl ()),fun a => by simpa [x,map_ofNat] using h (.inr (.inl a)),
      fun i => h (.inr (.inr i))⟩
  have hi (a : A) : IsIntegral ℤ ((D:F) * j (x a)) := by
    rw [← map_natCast j, ← map_mul]
    exact IsIntegral.map j.toIntAlgHom (show IsIntegral ℤ _ from hx a)
  refine ⟨parts (IdealClears (Ideal.span {(D:𝓞 F)})) ?_,fun φ =>
    parts (fun y => ‖φ y‖ ≤ _) ?_,?_⟩
  · intro a b hb
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hb
    refine ⟨c * ⟨_,hi a⟩,?_⟩
    rw [map_mul,map_natCast]
    change (D:F) * (c:F) * j (x a) = (c : F) * ((D:F) * j (x a))
    ac_rfl
  · intro a
    exact le_max_of_le_right (le_max_of_le_left (hT ⟨(φ.comp j,a),rfl⟩))
  · intro K _ _ _ φ
    apply parts (fun y => ‖φ y‖ ≤ _)
    intro a
    apply le_max_of_le_right
    apply le_max_of_le_right
    have h := finalJetIntegral_norm φ ⟨_,hi a⟩
    change ‖φ ((D:F) * j (x a))‖ ≤ 1 at h
    rw [map_mul,map_natCast,norm_mul,← map_natCast (algebraMap ℚ_[p] K) D,
      norm_algebraMap'] at h
    rw [← one_div,le_div_iff₀ (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hd.ne')),mul_comm]
    exact h
#print axioms rawPsiBase
end Q484.Signed.Direct
