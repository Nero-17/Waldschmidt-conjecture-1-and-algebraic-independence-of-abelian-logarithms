import Q484.CrystalFull.TransportLineMarked
import Q484.CrystalFull.JetDiscIntegral

namespace Q484.CrystalFull
open PowerSeries
variable {K E : Type*} [NormedField K] [CharZero K] [NormedField E] [CharZero E]

theorem jetStandardBase_embedding (ι : K →+* E) (A B : Polynomial K)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    :
    let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B h
    let r' := jetStandardBase (σ:=Unit) ι A B h
    PowerSeries.map ι r.α = r'.α ∧ PowerSeries.map ι r.β = r'.β ∧
      PowerSeries.map ι r.k = r'.k := by
  let Δ := A^3-27*B^2
  let Δ' := (A.map ι)^3-27*(B.map ι)^2
  have hd : Δ.map ι = Δ' := by
    simp only [Δ,Δ',Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,Polynomial.map_ofNat]
  have h' : Δ'.eval 0 ≠ 0 := by
    rw [← hd, ← map_zero ι, Polynomial.eval_map_apply,map_zero]
    exact (map_ne_zero ι).mpr h
  have hw (i : Bool) : PowerSeries.map ι (jetDiscSeries Δ i) = jetDiscSeries Δ' i := by
    cases i
    · exact PowerSeries.map_X ι
    · have e := congrArg (PowerSeries.map ι) (jetDisc_product Δ h)
      change PowerSeries.map ι (Polynomial.aeval (X : PowerSeries K) Δ * _) = _ at e
      rw [map_mul,← jetSeries_aeval_map,hd,map_one] at e
      exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one e)
        (e.trans (jetDisc_product Δ' h').symm)
  have he (p : MvPolynomial Bool K) :
      PowerSeries.map ι (MvPolynomial.aeval (jetDiscSeries Δ) p) =
        MvPolynomial.aeval (jetDiscSeries Δ') (MvPolynomial.map ι p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C,MvPolynomial.aeval_C,MvPolynomial.aeval_C]
      exact PowerSeries.map_C ι a
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp => simp only [map_mul,hp,MvPolynomial.map_X,MvPolynomial.aeval_X,hw]
  have ha := he (baseAlpha A B)
  have hb := he (baseBeta A B)
  rw [jetBase_mapAlpha] at ha
  rw [jetBase_mapBeta] at hb
  simp only [jetStandardBase,Polynomial.map_id,hd,Δ,Δ']
  refine ⟨ha,hb,?_⟩
  rw [map_mul,map_mul,map_mul,hb,← jetSeries_aeval_map,PowerSeries.map_C,
    PowerSeries.map_C,map_inv₀ ι,map_inv₀ ι,map_ofNat ι,map_ofNat ι]

theorem jetStandardFlow_embedding (ι : K →+* E) (A B : Polynomial K)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K)) :
    let r := jetStandardBase (σ:=Unit) (RingHom.id K) A B h
    let s := jetStandardBase (σ:=Unit) ι A B h
    L.map derivative = !![r.α,r.β;-r.k,-r.α] * L →
    (L.map (PowerSeries.map ι)).map derivative = !![s.α,s.β;-s.k,-s.α] * L.map (PowerSeries.map ι) := by
  intro r s flow
  obtain ⟨ha,hb,hk⟩ := jetStandardBase_embedding ι A B h
  have eq : (!![r.α,r.β;-r.k,-r.α]).map (PowerSeries.map ι) = !![s.α,s.β;-s.k,-s.α] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [r,s,ha,hb,hk]
  rw [← eq,← Matrix.map_mul,← flow]
  ext i j n
  simp only [Matrix.map_apply,coeff_derivative,coeff_map,map_mul,map_add,map_natCast,map_one]
#print axioms jetStandardFlow_embedding
end Q484.CrystalFull



