import Q484.Katz.Entry77RowCut
import Q484.Smooth.Principal
namespace Q484.HeightGrid
open Q484.Katz Q484.Smooth NumberField
open scoped NumberField Classical
variable {F A T : Type} [Field F] [NumberField F]
noncomputable def guardScaleCoeff (p : ℕ) (w : A → ℕ) (c : T → F) (l : T → List A) (t : T) :=
  c t / (p:F)^((l t).map w).sum

theorem guardScaleIdentity {p : ℕ} (hp : 0 < p) (w : A → ℕ) (s : Finset T)
    (c : T → F) (l : T → List A) (x : A → F) :
    entry77Expand s (guardScaleCoeff p w c l) l (fun a => (p:F)^w a * x a) =
      entry77Expand s c l x := by
  have h (m : List A) : (m.map (fun a => (p:F)^w a * x a)).prod =
      (p:F)^(m.map w).sum * (m.map x).prod := by
    induction m with
    | nil => simp
    | cons a m ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,pow_add]
      ring
  unfold entry77Expand
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [h,guardScaleCoeff,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.ne'))]

theorem guardScaleClear {p a D r : ℕ} (hp : 0 < p) (w : A → ℕ) (hw : ∀ i, w i ≤ D)
    (c : T → F) (l : T → List A) (t : T) (hl : (l t).length ≤ r)
    (hc : IdealClears (Ideal.span {(a : 𝓞 F)}) (c t)) :
    IdealClears (Ideal.span {((a*p^(D*r) : ℕ) : 𝓞 F)}) (guardScaleCoeff p w c l t) := by
  have h (m : List A) : (m.map w).sum ≤ D*m.length := by
    induction m with
    | nil => simp
    | cons i m ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,add_comm]
      exact Nat.add_le_add ih (hw i)
  have he := (h (l t)).trans (Nat.mul_le_mul_left D hl)
  obtain ⟨b,hb⟩ := hc _ (Ideal.subset_span (Set.mem_singleton _))
  rw [map_natCast] at hb
  apply idealClears_natCast
  rw [guardScaleCoeff,Nat.cast_mul,Nat.cast_pow,← Nat.sub_add_cancel he,pow_add]
  have eq : (a:F) * ((p:F)^(D*r - ((l t).map w).sum) * (p:F)^((l t).map w).sum) *
      (c t / (p:F)^((l t).map w).sum) = (p:F)^(D*r - ((l t).map w).sum) * ((a:F)*c t) := by
    have hn : (p:F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    field_simp [hn]
  rw [eq,hb]
  exact (integralClosure ℤ F).toSubring.mul_mem
    ((integralClosure ℤ F).toSubring.pow_mem (by simp) _) (RingOfIntegers.isIntegral_coe b)

omit [NumberField F] in
theorem guardScaleArch {p : ℕ} (hp : 0 < p) (w : A → ℕ) (c : T → F)
    (l : T → List A) (t : T) (τ : F →+* ℂ) :
    ‖τ (guardScaleCoeff p w c l t)‖ ≤ ‖τ (c t)‖ := by
  rw [guardScaleCoeff,map_div₀,map_pow,map_natCast,norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (one_le_pow₀ (by exact_mod_cast hp))
#print axioms guardScaleIdentity
#print axioms guardScaleClear
#print axioms guardScaleArch
end Q484.HeightGrid



