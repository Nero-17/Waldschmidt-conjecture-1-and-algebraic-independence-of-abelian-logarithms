import Q484.Katz.Entry77CutField
namespace Q484.Katz
open Q484.CrystalFull PowerSeries Matrix
set_option maxHeartbeats 2200000
variable {σ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
  [IsUltrametricDist K] {φ : F →+* K} {A B : Polynomial F}
  {h : (A^3-27*B^2).eval 0 ≠ 0} {u : F}

theorem entry77CutClear (a : JetFrameData σ K (φ u))
    (ode : let r := jetStandardBase (σ:=σ) φ A B h
           a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L) :
    ∃ Δ : Polynomial F, ∃ P : Matrix (Fin 2) (Fin 2) (Polynomial F), Δ.eval 0 = 1 ∧
      ∀ i j, Polynomial.aeval (PowerSeries.X : PowerSeries K) (Δ.map φ) * PowerSeries.derivative (a.L i j) =
      ∑ l, Polynomial.aeval (PowerSeries.X : PowerSeries K) ((P i l).map φ) * a.L l j := by
  let r := jetStandardBase (σ:=σ) φ A B h
  let D := !![r.α,r.β;-r.k,-r.α]
  let Δ := A^3-27*B^2
  let ev := (Polynomial.aeval (X : PowerSeries K)).toRingHom.comp (Polynomial.mapRingHom φ)
  let g := jetDiscSeries (Δ.map φ)
  have hd : (Δ.map φ).eval 0 ≠ 0 := by
    have e : (Δ.map φ).eval 0 = φ (Δ.eval 0) := by simpa using (Polynomial.eval_map_apply φ Δ (0:F))
    exact e.trans_ne ((map_ne_zero φ).mpr h)
  have eq : Δ.map φ = (A.map φ)^3-27*(B.map φ)^2 := by simp [Δ,Polynomial.map_ofNat]
  have hw : Polynomial.aeval (g false) ((A.map φ)^3-27*(B.map φ)^2) * g true = 1 := by
    rw [← eq]
    exact jetDisc_product _ hd
  obtain ⟨ha,hb⟩ := baseConnection_eval g (A.map φ) (B.map φ) hw
  rw [← eq] at ha hb
  let U := -A^2*A.derivative+18*B*B.derivative
  let V := -6*A*B.derivative+9*A.derivative*B
  have hau : 4*ev Δ*r.α = ev U := by
    have e : U.map φ = -(A.map φ)^2*(A.map φ).derivative+18*(B.map φ)*(B.map φ).derivative := by
      simp [U,Polynomial.map_ofNat,Polynomial.derivative_map]
    change _ = Polynomial.aeval (X : PowerSeries K) (U.map φ)
    rw [e]
    exact ha
  have hbv : 2*ev Δ*r.β = ev V := by
    have e : V.map φ = -6*(A.map φ)*(B.map φ).derivative+9*(A.map φ).derivative*(B.map φ) := by
      simp [V,Polynomial.map_ofNat,Polynomial.derivative_map]
    change _ = Polynomial.aeval (X : PowerSeries K) (V.map φ)
    rw [e]
    exact hb
  have aux (n : F) : ev (Polynomial.C n) = C (φ n) := by
    change Polynomial.aeval (X : PowerSeries K) ((Polynomial.C n).map φ) = _
    rw [Polynomial.map_C,Polynomial.aeval_C]; rfl
  have mem (i j : Fin 2) : ev Δ * D i j ∈ ev.range := by
    have hα : ev Δ*r.α ∈ ev.range := by
      refine ⟨U * Polynomial.C (4:F)⁻¹,?_⟩
      rw [map_mul,aux,map_inv₀,map_ofNat,← hau]
      have hh : 4*C (4:K)⁻¹ = 1 := by rw [← map_ofNat C 4,← map_mul,mul_inv_cancel₀ (by norm_num : (4:K) ≠ 0),map_one]
      linear_combination ev Δ*r.α*hh
    have hβ : ev Δ*r.β ∈ ev.range := by
      refine ⟨V * Polynomial.C (2:F)⁻¹,?_⟩
      rw [map_mul,aux,map_inv₀,map_ofNat,← hbv]
      have hh : 2*C (2:K)⁻¹ = 1 := by rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ (by norm_num : (2:K) ≠ 0),map_one]
      linear_combination ev Δ*r.β*hh
    fin_cases i <;> fin_cases j
    · exact hα
    · exact hβ
    · change ev Δ * -(ev A*C (2:K)⁻¹*r.β*C (6:K)⁻¹) ∈ ev.range
      rw [mul_neg,← mul_assoc,mul_left_comm (ev Δ)]
      apply Subring.neg_mem
      have cn (n : F) : C (φ n) ∈ ev.range := ⟨_,aux n⟩
      exact Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ ⟨A,rfl⟩
        (by simpa only [map_inv₀,map_ofNat] using cn (2:F)⁻¹)) hβ) (by simpa only [map_inv₀,map_ofNat] using cn (6:F)⁻¹)
    · change ev Δ * -r.α ∈ ev.range
      rw [mul_neg]; exact Subring.neg_mem _ hα
  choose P hP using mem
  let z := Polynomial.C (Δ.eval 0)⁻¹
  refine ⟨z*Δ,Matrix.of (fun i j => z * P i j),by simp [z,show Δ.eval 0 ≠ 0 from h],?_⟩
  intro i j
  change ev (z*Δ) * derivative (a.L i j) = ∑ l, ev (z*P i l) * a.L l j
  have he : derivative (a.L i j) = (D * a.L) i j := congrArg (fun Y : Matrix (Fin 2) (Fin 2) (PowerSeries K) => Y i j) ode
  rw [he,Matrix.mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul,map_mul,hP]; ring
#print axioms entry77CutClear
end Q484.Katz

