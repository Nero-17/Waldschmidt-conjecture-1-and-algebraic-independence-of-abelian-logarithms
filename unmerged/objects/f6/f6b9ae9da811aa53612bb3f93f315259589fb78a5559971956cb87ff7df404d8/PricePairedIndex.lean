import Q484.Criterion.PairedModel
import Q484.TraceFull.AsymTerms
import Q484.Division.Places

namespace Q484.Signed
open Q484.Criterion Q484.Scales Q484.Division Filter NumberField IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 2000000

private theorem pairBound {m t s d e f : ℕ} (hm : 2 ≤ m) (ht : t ≤ m)
    (hs : s ≤ m) (hd : d ≤ m^f) (A B P : Type) [Fintype A] [Fintype B] [Fintype P] [DecidableEq P]
    (ha : Fintype.card A ≤ m^e) (hb : Fintype.card B ≤ m^e) :
    let K := A × (P → Fin (t*d+1)) × B
    let deg := 1 + t*(2 + 2*s)
    Fintype.card K ≤ Fintype.card (PairedIndex (m^14) deg K) ∧
    Fintype.card (PairedIndex (m^14) deg K) ≤ m^(1+(21+(e+((1+f+1)*Fintype.card P+e)))) := by
  intro K deg
  have hcard : Fintype.card (PairedIndex (m^14) deg K) = 2*((2*m^14*deg+1)*Fintype.card K) := by
    simp only [PairedIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [hcard]
  refine ⟨(Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (by decide)),?_⟩
  have hgrid : t*d+1 ≤ m^(1+f+1) := grid_degree_succ hm (by
    rw [pow_add,pow_one]; exact Nat.mul_le_mul ht hd)
  have hK : Fintype.card K ≤ m^(e+((1+f+1)*Fintype.card P+e)) := by
    simp only [K,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    rw [pow_add m e,pow_add m _ e,pow_mul]
    exact Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.pow_le_pow_left hgrid _) hb)
  have hdeg : deg ≤ m^5 := by
    have h : 2+2*s ≤ m^3 := by
      rw [← show 2*(s+1)=2+2*s by ring,show (3:ℕ)=1+(1+1) by decide,pow_add,pow_one]
      exact Nat.mul_le_mul hm (grid_degree_succ hm (by simpa using hs))
    rw [show deg=t*(2+2*s)+1 by unfold deg; omega]
    apply grid_degree_succ (e:=4) hm
    rw [show (4:ℕ)=1+3 by decide,pow_add,pow_one]
    exact Nat.mul_le_mul ht h
  have hfac : 2*m^14*deg+1 ≤ m^21 := by
    apply grid_degree_succ (e:=20) hm
    rw [show (20:ℕ)=1+14+5 by decide,pow_add,pow_add m 1 14,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul hm le_rfl) hdeg
  rw [pow_add m 1,pow_one,pow_add m 21]
  exact Nat.mul_le_mul hm (Nat.mul_le_mul hfac hK)

theorem pricePairedIndex {seq D : ℕ → ℕ} (h : PaperScale seq D)
    {k : ℕ} (hk : 0 < k) (e f : ℕ) (B : ℝ) (P : Type) [Fintype P] [DecidableEq P] :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    let t := u^100
    ∀ (F Base L : Type) [Field F] [NumberField F] [Field Base] [NumberField Base]
      [Algebra Base F] [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ]
      (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
      [place.LiesOver (Ideal.span {(p : ℤ)})] (d s : ℕ),
      (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ B*(m:ℝ)^e → d ≤ m^f → s ≤ u →
      let K := ↥(primesOverFinset place (𝓞 F)) × (P → Fin (t*d+1)) × (F →ₐ[L] ℂ)
      Fintype.card K ≤ 2^u ∧ Fintype.card (PairedIndex (m^14) (1+t*(2+2*s)) K) ≤ 2^u := by
  have hout := exp_little (F := fun i => (auxU k (seq i) : ℝ)) (G := fun i => (seq i : ℝ))
    ((h.m_top.eventually (U_pos k)).mono fun _ hi => Nat.cast_pos.mpr hi)
    (tendsto_natCast_atTop_atTop.comp h.m_top)
    (((U_log k).comp_tendsto h.m_top).trans (h.log_R.trans h.log_D)) (100:ℕ) (show (0:ℝ)<1 by norm_num)
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 2), h.m_top.eventually (U_pos k),
    h.m_top.eventually (grid_size hk (1+(21+(e+1+((1+f+1)*Fintype.card P+(e+1)))))),
    Q484.Main.word_field_size h hk e B, hout.def (show (0:ℝ)<1 by norm_num)] with i hm hu hg hf ht
  intro m u t F Base L _ _ _ _ _ _ _ _ _ p hp place _ hplace d s hfield hd hs K
  have ht' : t ≤ m := by
    simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,one_mul,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ (auxU k (seq i) : ℝ)^100),Nat.abs_cast] at ht
    exact_mod_cast ht
  have hs' : s ≤ m := hs.trans ((by simpa using Nat.pow_le_pow_right hu (show 1 ≤ 100 by decide) : u ≤ t).trans ht')
  letI : (Ideal.span {(p : ℤ)}).IsMaximal := intPrime_isMaximal hp.out
  have hv := Q484.Quant.disc_places p F (by simp [hp.out.ne_zero]) (primesOverFinset place (𝓞 F))
    (fun v hv => ⟨(placeAbove_maximal (NeZero.ne place) ⟨v,hv⟩).isPrime,
      placeAbove_liesOver_int (NeZero.ne place) ⟨v,hv⟩ hplace⟩)
  have hF := (hf F hfield).1
  have hB : Fintype.card (F →ₐ[L] ℂ) ≤ m^(e+1) := by
    have he : Function.Injective (fun φ : F →ₐ[L] ℂ => φ.restrictScalars ℚ) := by
      intro φ ψ he
      exact AlgHom.ext fun x => DFunLike.congr_fun he x
    exact (Fintype.card_le_of_injective _ he).trans (by rw [AlgHom.card]; exact hF)
  obtain ⟨h₁,h₂⟩ := pairBound (e:=e+1) hm ht' hs' hd ↥(primesOverFinset place (𝓞 F))
    (F →ₐ[L] ℂ) P (by rw [Fintype.card_coe]; exact hv.trans hF) hB
  exact ⟨h₁.trans (h₂.trans hg),h₂.trans hg⟩

end Q484.Signed
