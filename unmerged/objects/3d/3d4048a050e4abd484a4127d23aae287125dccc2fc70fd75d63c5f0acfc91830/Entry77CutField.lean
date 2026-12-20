import Q484.Katz.Entry77CutJet
import Q484.CrystalFull.JetDiscIntegral
namespace Q484.Katz
open Q484.CrystalFull PowerSeries Matrix
set_option maxHeartbeats 1400000
variable {σ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
  [IsUltrametricDist K] {φ : F →+* K} {A B : Polynomial F}
  {h : (A^3-27*B^2).eval 0 ≠ 0} {u : F}

private theorem cutBase (φ : F →+* K) (Δ : Polynomial F) (hd : Δ.eval 0 ≠ 0)
    (P : MvPolynomial Bool F) :
    MvPolynomial.aeval (jetDiscSeries (Δ.map φ)) (MvPolynomial.map φ P) ∈
      (PowerSeries.map φ).range := by
  have hw (i : Bool) : jetDiscSeries (Δ.map φ) i ∈ (PowerSeries.map φ).range := by
    cases i
    · exact ⟨X,PowerSeries.map_X _⟩
    · have hz : (Δ.map φ).eval 0 ≠ 0 := by
        have eq : (Δ.map φ).eval 0 = φ (Δ.eval 0) := by
          simpa using (Polynomial.eval_map_apply φ Δ (0:F))
        exact eq.trans_ne ((map_ne_zero φ).mpr hd)
      have e := jetDisc_product (Δ.map φ) hz
      change Polynomial.aeval (X : PowerSeries K) (Δ.map φ) * _ = 1 at e
      rw [jetSeries_aeval_map] at e
      refine ⟨(Polynomial.aeval (X : PowerSeries F) Δ)⁻¹,?_⟩
      apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e)
      rw [← map_mul, PowerSeries.mul_inv_cancel _ (by rw [jetSeries_aeval_zero]; exact hd),map_one,e]
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.map_C,MvPolynomial.aeval_C]
    exact ⟨C a,PowerSeries.map_C _ _⟩
  | add p q hp hq => rw [map_add,map_add]; exact Subring.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.map_X,map_mul,MvPolynomial.aeval_X]
    exact Subring.mul_mem _ hp (hw i)

theorem entry77CutField (a : JetFrameData σ K (φ u))
    (ode : let r := jetStandardBase (σ:=σ) φ A B h
           a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L)
    (n : ℕ) (i j : Fin 2) : ∃ z : F, φ z = entry77Cut a.L (φ u) n i j := by
  let r := jetStandardBase (σ:=σ) φ A B h
  let D := !![r.α,r.β;-r.k,-r.α]
  have ha : r.α ∈ (PowerSeries.map φ).range := by
    have e := cutBase φ _ h (baseAlpha A B)
    rw [jetBase_mapAlpha] at e
    exact e
  have hb : r.β ∈ (PowerSeries.map φ).range := by
    have e := cutBase φ _ h (baseBeta A B)
    rw [jetBase_mapBeta] at e
    exact e
  have hc : r.c ∈ (PowerSeries.map φ).range := by
    refine ⟨Polynomial.aeval (X : PowerSeries F) A * C (2:F)⁻¹,?_⟩
    rw [map_mul,← jetSeries_aeval_map,PowerSeries.map_C,map_inv₀,map_ofNat]
    rfl
  have hk : r.k ∈ (PowerSeries.map φ).range := by
    have six : C (6:K)⁻¹ ∈ (PowerSeries.map φ).range :=
      ⟨C (6:F)⁻¹,by rw [PowerSeries.map_C,map_inv₀,map_ofNat]⟩
    exact Subring.mul_mem _ (Subring.mul_mem _ hc hb) six
  have hd (i j : Fin 2) : D i j ∈ (PowerSeries.map φ).range := by
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact Subring.neg_mem _ hk
    · exact Subring.neg_mem _ ha
  have mem (m : ℕ) (b k : Fin 2) : coeff m (a.L b k) ∈ φ.fieldRange := by
    induction m using Nat.strong_induction_on generalizing b k with
    | ind m ih =>
      cases m with
      | zero =>
        have init := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M b k) a.init
        rw [coeff_zero_eq_constantCoeff]
        change constantCoeff (a.L b k) = (1 : Matrix (Fin 2) (Fin 2) K) b k at init
        rw [init,Matrix.one_apply]
        split <;> simp
      | succ m =>
        have e : derivative (a.L b k) = (D * a.L) b k :=
          congrArg (fun M : Matrix (Fin 2) (Fin 2) (PowerSeries K) => M b k) ode
        have eq := congrArg (coeff m) e
        rw [coeff_derivative,Matrix.mul_apply,map_sum] at eq
        have nz : (m:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        rw [← mul_div_cancel_right₀ (coeff (m+1) (a.L b k)) nz,eq]
        apply Subfield.div_mem
        · apply Subfield.sum_mem
          intro l _
          rw [coeff_mul]
          apply Subfield.sum_mem
          intro t ht
          have ht' : t.1 + t.2 = m := by simpa using ht
          apply Subfield.mul_mem
          · obtain ⟨s,hs⟩ := hd b l
            rw [← hs,PowerSeries.coeff_map]
            exact ⟨_,rfl⟩
          · exact ih t.2 (by omega) l k
        · exact Subfield.add_mem _ (Subfield.natCast_mem _ _) (Subfield.one_mem _)
  change entry77Cut a.L (φ u) n i j ∈ φ.fieldRange
  exact Subfield.sum_mem _ fun m _ => Subfield.mul_mem _ (mem m i j)
    (Subfield.pow_mem _ (show φ u ∈ φ.fieldRange from ⟨u,rfl⟩) m)

#print axioms entry77CutField
end Q484.Katz
