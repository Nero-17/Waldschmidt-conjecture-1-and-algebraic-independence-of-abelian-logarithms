import Q484.Katz.Entry77TrimData
import Q484.Local.CorrectedReceive
namespace Q484.HeightGrid
open Q484.Division Q484.Mixed Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem entry77_bad_count {I : Type} [AddCommGroup I] [Fintype I] [DecidableEq I]
    (sample bad : Finset I) (c : ℕ)
    (h : ∀ x, (sample.filter fun y => x+y ∈ bad).card ≤ c) :
    sample.card * bad.card ≤ Fintype.card I * c := by
  have eq (y : I) : (∑ x : I, if x+y ∈ bad then 1 else 0 : ℕ) = bad.card := by
    have t := Equiv.sum_comp (Equiv.addRight y) (fun x => if x ∈ bad then (1 : ℕ) else 0)
    exact t.trans (by simp [← Finset.sum_filter])
  calc
    _ = ∑ y ∈ sample, (∑ x : I, if x+y ∈ bad then 1 else 0 : ℕ) := by simp [eq]
    _ = ∑ x : I, ∑ y ∈ sample, (if x+y ∈ bad then 1 else 0 : ℕ) := Finset.sum_comm
    _ ≤ ∑ _x : I, c := by
      refine Finset.sum_le_sum fun x _ => ?_
      simpa [← Finset.sum_filter] using h x
    _ = _ := by simp

theorem entry77_trim_costs {F I S : Type} [Fintype S] [Field F] [NumberField F]
    [AddCommGroup I] {d J : ℕ} [Fintype I] [DecidableEq I] [Nonempty I]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    {R : ℝ} (hr : 0 ≤ R) {c : ℕ} {cost recv arch : ℝ}
    (a : S → I → (Fin d → ℕ) → F)
    (data : jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c cost recv arch) :
    ∃ bad : ↥(primesOverFinset place (𝓞 F)) → Finset I,
      (∀ v, (bad v).card * R^62 ≤ (Fintype.card I : ℝ) * c) ∧
      ∀ v u y, y ∉ bad v → ∀ j, (∑ t, j t) ≤ J →
        ‖algebraMap F (receiveField F q place v) (a u y j)‖ ≤ (2:ℝ)^recv := by
  obtain ⟨sample,p,B,bad,bad',H,b,aa,A,Hbudget,recvHeight,aMax,hs,hp,hp',hf,ha,hh,hb,hrow,
    reg,reg',hA,hcst,hb₀,haa,hbudget,hrate,hmax,hcost,hrecv,harch⟩ := data
  refine ⟨fun v => bad (FinitePlace.mk (vPrime (NeZero.ne place) v)),?_,?_⟩
  · intro v
    let l := FinitePlace.mk (vPrime (NeZero.ne place) v)
    have hh' : R^62 ≤ (sample.card:ℝ) := by
      rw [show 62 = 31 * 2 by decide, pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hp' 2).trans (by exact_mod_cast hp)
    have he := entry77_bad_count sample (bad l) c (hf l)
    rw [mul_comm] at he
    exact (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (bad l).card)).trans (by exact_mod_cast he)
  · intro v u y hy j hj
    have he := receiveWeighted q place v (a u y j) recvHeight
      ((reg _ u y hy j hj ()).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hrate v)))
    have hfac : 1 ≤ (sample.card.factorial : ℝ)^c :=
      one_le_pow₀ (by exact_mod_cast Nat.factorial_pos sample.card)
    exact he.trans ((le_mul_of_one_le_right (by positivity) hfac).trans ((le_max_right _ _).trans hrecv))
#print axioms entry77_trim_costs
end Q484.HeightGrid

