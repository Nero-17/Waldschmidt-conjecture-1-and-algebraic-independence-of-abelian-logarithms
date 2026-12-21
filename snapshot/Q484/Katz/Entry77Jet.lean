import Q484.Katz.Entry77Constant
import Q484.CrystalFull.JetEndpointRing

namespace Q484.Katz
open Q484.CrystalFull PowerSeries Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true
variable {K : Type*} [NormedField K] [IsUltrametricDist K] (u c : K)

def entry77Ring : Subalgebra K (PowerSeries K) where
  __ := jetConvergent u
  algebraMap_mem' a := by
    obtain ⟨f,hf,_⟩ := jetAt_C u a
    change C a ∈ jetConvergent u
    rw [← hf]
    exact f.property

def entry77Center : entry77Ring u →ₐ[K] K where
  __ := constantCoeff.comp (entry77Ring u).val.toRingHom
  commutes' z := by
    change constantCoeff (C z) = z
    simp

def entry77Endpoint : entry77Ring u →ₐ[K] K where
  __ := jetAt u
  commutes' z := by
    obtain ⟨f,hf,hz⟩ := jetAt_C u z
    change jetAt u (⟨C z,_⟩ : jetConvergent u) = z
    exact (congrArg (jetAt u) (Subtype.ext hf.symm)).trans hz

private theorem jetXSum : HasSum (jetEndpointTerm u X) u := by
  have h : jetEndpointTerm u X 1 = u := by simp [jetEndpointTerm]
  simpa only [h] using hasSum_single (f:=jetEndpointTerm u X) 1
    (fun n hn => by simp [jetEndpointTerm,coeff_X,hn])

def entry77X : entry77Ring u :=
  algebraMap K (entry77Ring u) c + ⟨X,(jetXSum u).summable⟩

theorem entry77X_center : entry77Center u (entry77X u c) = c := by
  change constantCoeff (C c + X) = c
  simp

theorem entry77X_endpoint : entry77Endpoint u (entry77X u c) = c + u := by
  rw [entry77X,map_add,AlgHom.commutes]
  exact congrArg (c + ·) (jetXSum u).tsum_eq

variable [CharZero K]

instance entry77CharZero : CharZero (entry77Ring u) := ⟨fun m n h => by
  simpa only [map_natCast,Nat.cast_inj] using congrArg (entry77Center u) h⟩

instance entry77Rat : Algebra ℚ (entry77Ring u) :=
  ((algebraMap K (entry77Ring u)).comp (algebraMap ℚ K)).toAlgebra

example : Algebra ℚ (PowerSeries K) := inferInstance

variable [CompleteSpace K]

theorem entry77Derivative_mem (a : entry77Ring u) :
    derivative (a : PowerSeries K) ∈ entry77Ring u := by
  rw [show (derivative (a : PowerSeries K) ∈ entry77Ring u) ↔
      Summable (fun n => coeff n (derivative (a : PowerSeries K)) * u^n) from Iff.rfl]
  by_cases hu : u = 0
  · exact (hasSum_single 0 (fun n hn => mul_eq_zero_of_right _ (by rw [hu,zero_pow hn]))).summable
  have hf : Summable (fun n => coeff n (a : PowerSeries K) * u^n) := a.property
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
  have lim := (hf.comp (tendsto_add_atTop_nat 1)).div_const ‖u‖
  rw [zero_div] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ lim
  intro n
  simp only [Function.comp_apply,coeff_derivative,norm_mul,pow_succ]
  rw [← mul_assoc, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) (by
      simpa using IsUltrametricDist.norm_natCast_le_one K (n+1))) (norm_nonneg _)

def entry77JetD : entry77Ring u →+ entry77Ring u where
  toFun a := 2*entry77X u c*(entry77X u c-1)*⟨derivative a.val,entry77Derivative_mem u a⟩
  map_zero' := by
    apply Subtype.ext
    exact map_zero (entry77D (entry77X u c : PowerSeries K))
  map_add' := by
    intro a b
    apply Subtype.ext
    exact map_add (entry77D (entry77X u c : PowerSeries K)) a.val b.val

theorem entry77Jet_prod (a b : entry77Ring u) :
    entry77JetD u c (a*b) = entry77JetD u c a * b + a * entry77JetD u c b := by
  apply Subtype.ext
  exact entry77D_prod (entry77X u c : PowerSeries K) a.val b.val

theorem entry77Jet_dx :
    entry77JetD u c (entry77X u c) = 2*entry77X u c*(entry77X u c-1) := by
  apply Subtype.ext
  change 2*(C c+X)*(C c+X-1)*derivative (C c+X) = 2*(C c+X)*(C c+X-1)
  rw [map_add,derivative_C,derivative_X,zero_add,mul_one]

theorem entry77Jet_dc (z : K) :
    entry77JetD u c (algebraMap K (entry77Ring u) z) = 0 := by
  apply Subtype.ext
  change 2*(C c+X)*(C c+X-1)*derivative (C z) = 0
  rw [derivative_C,mul_zero]

theorem entry77Jet_constant :
    ∀ a, entry77JetD u c a = 0 → entry77Endpoint u a = entry77Center u a := by
  have h : (C c + X : PowerSeries K) * (C c + X - 1) ≠ 0 := by
    apply mul_ne_zero
    · intro he
      have hz := congrArg (coeff 1) he
      simp [coeff_C] at hz
    · intro he
      have hz := congrArg (coeff 1) he
      simp [coeff_C] at hz
  exact entry77_subalgebra_constant (entry77Ring u) h (entry77JetD u c) (fun _ => rfl)
    (entry77Center u).toRingHom (entry77Endpoint u).toRingHom
    (fun z => ((entry77Endpoint u).commutes z).trans ((entry77Center u).commutes z).symm)

#print axioms entry77Jet_constant
#print axioms entry77Jet_prod
#print axioms entry77Jet_dx
#print axioms entry77Jet_dc
#print axioms entry77X_center
#print axioms entry77X_endpoint
end
end Q484.Katz
