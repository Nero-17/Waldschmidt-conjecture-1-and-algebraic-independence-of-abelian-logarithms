import Q484.HeightFull.MarkedCurveRatio
import Q484.HeightFull.OrbitShiftLambdaGlobal
import Q484.HeightFull.MarkedPhysicalUnits
import Q484.HeightFull.MarkedUnitWeight
namespace Q484.HeightFull
open NumberField Q484.Local Q484.AddChange Q484.Height.MarkedProjection Q484.Height.SigmaPeriods Real
open scoped Classical
set_option maxHeartbeats 1600000
variable {I L : Type} {K : I → Type} [Field L] [NumberField L]
    [Fintype I] [∀ i, Fintype (K i)]

theorem markedParameterFinite (u t : ∀ i, K i → L) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
      (W : WeierstrassCurve.Affine L),
      ∃ c : FinitePlace F → ℝ, (∀ v, 0 ≤ c v) ∧ (∀ s, coefficientCost s c (fun _ => 0) ≤ H) ∧
      ∀ (i : I) (j : K i) (P : (W.baseChange F).Point),
      markedX P = algebraMap L F (u i j) → markedY P = algebraMap L F (t i j) →
      ∀ v : FinitePlace F, v (gridParameter W P) ≤ exp (c v) ∧ v ((gridParameter W P)⁻¹) ≤ exp (c v) := by
  let fixed : (Σ i, K i) × Bool → L := fun p =>
    let x := -2 * u p.1.1 p.1.2 / t p.1.1 p.1.2
    if p.2 then x⁻¹ else x
  obtain ⟨H,hH,ext⟩ := Q484.Height.MarkedUnit.finite_weight fixed (fun _ : Empty => (1:Lˣ))
  refine ⟨H,hH,?_⟩
  intro F _ _ _ W
  obtain ⟨c,b,hc,hb,cost,_,_,fin,arch⟩ := ext F
  refine ⟨c,hc,?_,?_⟩
  · intro s
    refine le_trans ?_ (cost s)
    unfold coefficientCost
    exact add_le_add le_rfl (Finset.sum_le_sum fun v _ =>
      mul_le_mul_of_nonneg_left (hb v) (by positivity))
  intro i j P hx hy v
  have eq : gridParameter W P = algebraMap L F (-2 * u i j / t i j) := by
    rw [gridParameter,map_div₀,map_mul,map_neg,map_ofNat,← hx,← hy]
    cases P <;> rfl
  have inc (z : F) (hz : gridParameter W P = z ∨ (gridParameter W P)⁻¹ = z) :
      ∃ k, algebraMap L F (fixed k) = z := by
    rcases hz with rfl|rfl
    · exact ⟨(⟨i,j⟩,false),eq.symm⟩
    · refine ⟨(⟨i,j⟩,true),?_⟩
      change algebraMap L F ((-2 * u i j / t i j)⁻¹) = _
      rw [map_inv₀,eq]
  obtain ⟨k,hk⟩ := inc _ (.inl rfl)
  obtain ⟨l,hl⟩ := inc _ (.inr rfl)
  exact ⟨hk ▸ fin v k,hl ▸ fin v l⟩

variable {F : Type} [Field F] [NumberField F]

theorem markedFiniteAdd (s : Finset (FinitePlace F)) (f g : FinitePlace F → ℝ) :
    coefficientCost s (fun v => f v + g v) (fun _ => 0) =
      coefficientCost s f (fun _ => 0) + coefficientCost s g (fun _ => 0) := by
  simpa only [add_zero] using coefficientCost_add s f g (fun _ => 0) (fun _ => 0)

theorem markedFiniteCombine {Rows : Type} (a : Rows → Values (F:=F) K)
    (ok : Rows → Prop) (M N : ℕ) (hm : 0 < M) (hn : 0 < N) (j : Rows → ℕ) (hx : ∀ y, (a y).X = (j y:F)/N)
    (recv : Finset (FinitePlace F)) (bad : FinitePlace F → Finset Rows) (pure : Finset Rows)
    (r b c p d : FinitePlace F → ℝ) (R B C P D : ℝ)
    (hr : ∀ v, 0 ≤ r v) (hb : ∀ v, 0 ≤ b v) (hc : ∀ v, 0 ≤ c v)
    (hp : ∀ v, 0 ≤ p v) (hd : ∀ v, 0 ≤ d v)
    (cr : ∀ s, coefficientCost s r (fun _ => 0) ≤ R)
    (cb : ∀ s, coefficientCost s b (fun _ => 0) ≤ B)
    (cc : ∀ s, coefficientCost s c (fun _ => 0) ≤ C)
    (cp : ∀ s, coefficientCost s p (fun _ => 0) ≤ P)
    (cd : ∀ s, coefficientCost s d (fun _ => 0) ≤ D)
    (hrecv : ∀ v ∈ recv, ∀ y, y ∉ bad v → y ∉ pure → ∀ i,
      v (ratio (point (ok y) (a y)) i) ≤ exp (r v))
    (outside : ∀ v ∉ recv, ∀ y, y ∉ bad v → y ∉ pure → ok y →
      (∀ i, v ((a y).B i) ≤ exp (b v)) ∧
      (∀ z, markedCurveOutputs (a y) z → v z ≤ exp (c v)) ∧
      ∀ i k, ∃ u t : F, (a y).Y i k = u*t ∧ v u ≤ exp (p v) ∧ v (u⁻¹) ≤ exp (p v) ∧
      log (max 1 (max (v t) (v (t⁻¹)))) ≤ 66*d v + 14*log ((v ((M*N:ℕ):F))⁻¹)) :
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ R+B+C+P+66*D+15*log (M*N:ℕ)) ∧
      ∀ v y, y ∉ bad v → y ∉ pure → ∀ i, v (ratio (point (ok y) (a y)) i) ≤ exp (g v) := by
  let l := fun v : FinitePlace F => log ((v ((M*N:ℕ):F))⁻¹)
  have hl : ∀ v, 0 ≤ l v := integerLog_nonneg (M*N)
  let g := fun v => r v+b v+c v+p v+66*d v+15*l v
  have nn (v) : 0 ≤ g v := by
    have := hr v; have := hb v; have := hc v; have := hp v; have := hd v; have := hl v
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
    rw [markedFiniteAdd,markedFiniteAdd,markedFiniteAdd,markedFiniteAdd,markedFiniteAdd,scale,scale]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (cr s) (cb s))
      (cc s)) (cp s)) (mul_le_mul_of_nonneg_left (cd s) (by norm_num)))
      (mul_le_mul_of_nonneg_left cl (by norm_num))
  intro v y good pure'
  have bounds : r v ≤ g v ∧ b v ≤ g v ∧ c v ≤ g v ∧ l v ≤ g v ∧
      p v + (66*d v + 14*l v) ≤ g v := by
    unfold g
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith [hr v,hb v,hc v,hp v,hd v,hl v]
  obtain ⟨r',b',c',l',t'⟩ := bounds
  by_cases h : v ∈ recv
  · exact fun i => (hrecv v h y good pure' i).trans (exp_le_exp.mpr r')
  have out := outside v h y good pure'
  refine markedCurveRatioPlace (ok:=ok y) (a y) v (map_zero v) (map_one v) (g v) (nn v) ?_
    (fun ho i => ((out ho).1 i).trans (exp_le_exp.mpr b'))
    (fun ho z hz => ((out ho).2.1 z hz).trans (exp_le_exp.mpr c')) ?_
  · intro _
    have hmul : (j y:F) / N = ((M * j y:ℕ):F) / ((M*N:ℕ):F) := by rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm.ne')]
    rw [hx,hmul,div_eq_mul_inv,map_mul,map_inv₀]
    have hv : 0 < v ((M*N:ℕ):F) := v.val.pos (Nat.cast_ne_zero.mpr (mul_pos hm hn).ne')
    have ht : v ((M*j y:ℕ):F) ≤ 1 := (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
      (by simp) (map_one v)
    refine le_trans ?_ (exp_le_exp.mpr l')
    rw [show exp (l v) = (v ((M*N:ℕ):F))⁻¹ from exp_log (by positivity)]
    exact mul_le_of_le_one_left (by positivity) ht
  intro ho i k
  obtain ⟨u,t,eq,hu,hu',ht⟩ := (out ho).2.2 i k

  have hh := (log_le_iff_le_exp (by positivity : 0 < max 1 (max (v t) (v (t⁻¹))))).mp ht
  obtain ⟨ht₁,ht₂⟩ := max_le_iff.mp (max_le_iff.mp hh).2
  refine ⟨_,t',?_⟩
  rw [eq,mul_inv,map_mul,map_mul,exp_add]
  exact ⟨mul_le_mul hu ht₁ (NonnegHomClass.apply_nonneg v _) (exp_pos _).le,
    mul_le_mul hu' ht₂ (NonnegHomClass.apply_nonneg v _) (exp_pos _).le⟩

#print axioms markedFiniteCombine
end Q484.HeightFull



