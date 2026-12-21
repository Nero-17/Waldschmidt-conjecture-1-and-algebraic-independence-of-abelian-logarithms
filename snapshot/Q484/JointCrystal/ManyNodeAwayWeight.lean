import Q484.HeightFull.MarkedFiniteCombine
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Local Q484.Height.MarkedProjection NumberField Real Q484.AddChange
open scoped Classical
set_option maxHeartbeats 2200000
variable {F : Type} [Field F] [NumberField F]
theorem manyNodeAwayWeight (M N : ℕ) (hm : 0 < M) (hn : 0 < N)
    (b c p d : FinitePlace F → ℝ) (B C P₀ D : ℝ)
    (hb : ∀ v, 0 ≤ b v) (hc : ∀ v, 0 ≤ c v)
    (hp : ∀ v, 0 ≤ p v) (hd : ∀ v, 0 ≤ d v)
    (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ B)
    (cc : ∀ s, coefficientCost s c (fun _ => 0) ≤ C)
    (cp : ∀ s, coefficientCost s p (fun _ => 0) ≤ P₀)
    (cd : ∀ s, coefficientCost s d (fun _ => 0) ≤ D)
    
    : ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ B+C+P₀+66*D+15*log (M*N:ℕ)) ∧
      ∀ (v : FinitePlace F) {I : Type} {K : I → Type} (a : Values (F:=F) K)
        (ok : Prop) (j : ℕ), a.X = (j:F)/N →
        (ok → ∀ i, v (a.B i) ≤ exp (b v)) →
        (ok → ∀ z, markedCurveOutputs a z → v z ≤ exp (c v)) →
        (ok → ∀ i k, ∃ u t : F, a.Y i k = u*t ∧ v u ≤ exp (p v) ∧ v (u⁻¹) ≤ exp (p v) ∧
         log (max 1 (max (v t) (v (t⁻¹)))) ≤ 66*d v + 14*log ((v ((M*N:ℕ):F))⁻¹)) →
        ∀ i, v (ratio (point ok a) i) ≤ exp (g v) := by
  let l := fun v : FinitePlace F => log ((v ((M*N:ℕ):F))⁻¹)
  have hl : ∀ v, 0 ≤ l v := integerLog_nonneg (M*N)
  let g := fun v => b v+c v+p v+66*d v+15*l v
  have nn (v) : 0 ≤ g v := by
    have := hb v; have := hc v; have := hp v; have := hd v; have := hl v
    unfold g
    positivity
  refine ⟨g,nn,?_,?_⟩
  · intro s
    have scale (f : FinitePlace F → ℝ) (k : ℝ) :
        coefficientCost s (fun v => k*f v) (fun _ => 0) = k*coefficientCost s f (fun _ => 0) := by
      simp only [coefficientCost,mul_zero,Finset.sum_const_zero,add_zero,Finset.mul_sum,mul_div_assoc]
    have cl : coefficientCost s l (fun _ => 0) ≤ log (M*N:ℕ) := by
      simpa only [coefficientCost,l,log_inv,mul_zero,Finset.sum_const_zero,add_zero] using Q484.Height.orbitIntegerCost s (M*N) (mul_pos hm hn).ne'
    unfold g
    rw [markedFiniteAdd,markedFiniteAdd,markedFiniteAdd,markedFiniteAdd,scale,scale]
    exact add_le_add (add_le_add (add_le_add (add_le_add (cb s)
      (cc s)) (cp s)) (mul_le_mul_of_nonneg_left (cd s) (by norm_num)))
      (mul_le_mul_of_nonneg_left cl (by norm_num))

  intro v I K a ok j hx vec curve unit
  have bounds : b v ≤ g v ∧ c v ≤ g v ∧ l v ≤ g v ∧
      p v + (66*d v + 14*l v) ≤ g v := by
    unfold g
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [hb v,hc v,hp v,hd v,hl v]
  obtain ⟨b',c',l',t'⟩ := bounds

  refine markedCurveRatioPlace (ok:=ok) a v (map_zero v) (map_one v) (g v) (nn v) ?_
    (fun ho i => (vec ho i).trans (exp_le_exp.mpr b'))
    (fun ho z hz => (curve ho z hz).trans (exp_le_exp.mpr c')) ?_
  · intro _
    have hmul : (j:F) / N = ((M * j:ℕ):F) / ((M*N:ℕ):F) := by rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')]
    rw [hx,hmul,div_eq_mul_inv,map_mul,map_inv₀]
    have hv : 0 < v ((M*N:ℕ):F) := v.val.pos (Nat.cast_ne_zero.mpr (mul_pos hm hn).ne')
    have ht : v ((M*j:ℕ):F) ≤ 1 := (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
      (by simp) (map_one v)
    refine le_trans ?_ (exp_le_exp.mpr l')
    rw [show exp (l v) = (v ((M*N:ℕ):F))⁻¹ from exp_log (by positivity)]
    exact mul_le_of_le_one_left (by positivity) ht
  intro ho i k
  obtain ⟨u,t,eq,hu,hu',ht⟩ := unit ho i k

  have hh := (log_le_iff_le_exp (by positivity : 0 < max 1 (max (v t) (v (t⁻¹))))).mp ht
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp (max_le_iff.mp hh).2
  refine ⟨_,t',?_⟩
  rw [eq,mul_inv,map_mul,map_mul,exp_add]
  exact ⟨mul_le_mul hu ht₁ (NonnegHomClass.apply_nonneg v _) (exp_pos _).le,
    mul_le_mul hu' ht₂ (NonnegHomClass.apply_nonneg v _) (exp_pos _).le⟩


#print axioms manyNodeAwayWeight
end Q484.JointCrystal
