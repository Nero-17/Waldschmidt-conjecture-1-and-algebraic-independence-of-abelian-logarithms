import N28ScaledJetOperatorCompat
import Q484.Katz.Entry77Constant

namespace Q484.Katz
open PowerSeries
noncomputable section
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096

variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

private theorem n28CenterRestores (u a h : K) (ha : a ≠ 0) (ha1 : a ≠ 1)
    (hh : h ≠ 0) (z : entry77Ring u) (hz : entry77ScaledD u a h z = 0) :
    z = algebraMap K (entry77Ring u) (entry77Center u z) := by
  let x := (entry77ScaledX u a h).val
  have center : constantCoeff x = a := entry77ScaledX_center u a h
  have ht : x * (x - 1) ≠ 0 := by
    intro he
    have he' := congrArg (constantCoeff (R := K)) he
    rw [map_mul,map_sub,map_one,map_zero,center] at he'
    exact mul_ne_zero ha (sub_ne_zero.mpr ha1) he'
  have hc : (C h⁻¹ : PowerSeries K) ≠ 0 := by
    intro he
    exact inv_ne_zero hh (by simpa using congrArg constantCoeff he)
  have hd : entry77D x z.val = 0 := by
    refine (mul_eq_zero.mp (show C h⁻¹ * entry77D x z.val = 0 from ?_)).resolve_left hc
    have he := congrArg Subtype.val hz
    rw [entry77ScaledD_apply] at he
    change C h⁻¹ * (2*x*(x-1)*derivative z.val) = 0
    rw [← mul_assoc,mul_comm (C h⁻¹)]
    exact he
  exact Subtype.ext (entry77_eq_constant ht hd)

private theorem n28Rows (u a h : K) (hh : h ≠ 0)
    (T : Matrix (Fin 2) (Fin 2) (entry77Ring u))
    (sys : T.map (flexJetD u a h) = algebraMap K (entry77Ring u) h •
      (!![0,1;-(flexX u a h * (flexX u a h - 1)),0] * T)) :
    ∀ j, entry77ScaledD u a h (T 0 j) = T 1 j ∧
      entry77ScaledD u a h (T 1 j) =
        -(entry77ScaledX u a h * (entry77ScaledX u a h - 1)) * T 0 j := by
  let φ := algebraMap K (entry77Ring u)
  have inv : φ h⁻¹ * φ h = 1 := by rw [← map_mul,inv_mul_cancel₀ hh,map_one]
  have scaled : T.map (entry77ScaledD u a h) = φ h⁻¹ • T.map (flexJetD u a h) := by
    apply Matrix.ext
    intro i j
    exact (n28_flexD_scaled u a h (T i j)).symm
  rw [sys,smul_smul] at scaled
  change T.map (entry77ScaledD u a h) = (φ h⁻¹ * φ h) •
    (!![0,1;-(flexX u a h * (flexX u a h - 1)),0] * T) at scaled
  rw [inv,one_smul,n28_flexX_scaled] at scaled
  intro j
  have row (i : Fin 2) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (entry77Ring u) => M i j) scaled
  constructor
  · simpa [Matrix.mul_apply,Fin.sum_univ_two] using row 0
  · simpa [Matrix.mul_apply,Fin.sum_univ_two] using row 1

private theorem n28Cross (u a h : K) (ha : a ≠ 0) (ha1 : a ≠ 1) (hh : h ≠ 0)
    (T U : Matrix (Fin 2) (Fin 2) (entry77Ring u))
    (sys : T.map (flexJetD u a h) = algebraMap K (entry77Ring u) h •
      (!![0,1;-(flexX u a h * (flexX u a h - 1)),0] * T))
    (sys' : U.map (flexJetD u a h) = algebraMap K (entry77Ring u) h •
      (!![0,1;-(flexX u a h * (flexX u a h - 1)),0] * U))
    (i j : Fin 2) :
    T 0 i * U 1 j - T 1 i * U 0 j = algebraMap K (entry77Ring u)
      (entry77Center u (T 0 i) * entry77Center u (U 1 j) -
       entry77Center u (T 1 i) * entry77Center u (U 0 j)) := by
  obtain ⟨t₀,t₁⟩ := n28Rows u a h hh T sys i
  obtain ⟨u₀,u₁⟩ := n28Rows u a h hh U sys' j
  have hz : entry77ScaledD u a h (T 0 i * U 1 j - T 1 i * U 0 j) = 0 := by
    rw [map_sub,entry77Scaled_prod,entry77Scaled_prod,t₀,t₁,u₀,u₁]
    ring
  have he := n28CenterRestores u a h ha ha1 hh _ hz
  rw [map_sub (entry77Center u),map_mul (entry77Center u),map_mul (entry77Center u)] at he
  exact he

private theorem n28TwoRows {R : Type} [CommRing R] (a b c d x y z w : R)
    (det : a*d-c*b = 1) (h₀ : a*y-c*x = a*w-c*z) (h₁ : b*y-d*x = b*w-d*z) :
    x = z ∧ y = w := by
  constructor
  · calc
      x = (a*d-c*b)*x := by rw [det,one_mul]
      _ = b*(a*y-c*x)-a*(b*y-d*x) := by ring
      _ = b*(a*w-c*z)-a*(b*w-d*z) := by rw [h₀,h₁]
      _ = (a*d-c*b)*z := by ring
      _ = z := by rw [det,one_mul]
  · calc
      y = (a*d-c*b)*y := by rw [det,one_mul]
      _ = d*(a*y-c*x)-c*(b*y-d*x) := by ring
      _ = d*(a*w-c*z)-c*(b*w-d*z) := by rw [h₀,h₁]
      _ = (a*d-c*b)*w := by ring
      _ = w := by rw [det,one_mul]

/-- N28solution, after the N22 horizontal pullback and the N28conn change
of basis on the common disc. Instantiate δ,a,n with the actual displacement,
CM centre and scale, and e with the prescribed algebraic parameter.
Replace T by the gauged pullback times the lower triangular initial matrix
and U by the second candidate on that same disc. Discharge sys,sys' by
the two transformed equations and init,init' by their centre computations.
Use the endpoint equality before the endpoint comparison. Restore these
calls and recheck once the parent disc and existence data are signed. -/
theorem n28HorizontalPairUnique (δ a e : K) (n : ℕ) (ha : a ≠ 0) (ha1 : a ≠ 1) :
    let h := (2 : K)^n
    let u := δ/h
    let x := flexX u a h
    let A : Matrix (Fin 2) (Fin 2) (entry77Ring u) := !![0,1;-(x*(x-1)),0]
    ∀ T U : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      T.map (flexJetD u a h) = algebraMap K (entry77Ring u) h • (A * T) →
      U.map (flexJetD u a h) = algebraMap K (entry77Ring u) h • (A * U) →
      T.map (entry77Center u) = !![1,0;e,1] →
      U.map (entry77Center u) = !![1,0;e,1] →
      T = U ∧ (∀ i j, T i j = U i j) ∧ T.map (entry77Endpoint u) = U.map (entry77Endpoint u) := by
  intro h u x A T U sys sys' init init'
  have hh : h ≠ 0 := pow_ne_zero n (by norm_num)
  have center (i j : Fin 2) : entry77Center u (T i j) = entry77Center u (U i j) :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) (init.trans init'.symm)
  have value (i j : Fin 2) : entry77Center u (T i j) = (!![1,0;e,1] : Matrix (Fin 2) (Fin 2) K) i j :=
    congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) init
  have det : T 0 0 * T 1 1 - T 1 0 * T 0 1 = 1 := by
    rw [n28Cross u a h ha ha1 hh T T sys sys 0 1]
    simp [value]
  have eq (i j : Fin 2) :
      T 0 i * T 1 j - T 1 i * T 0 j = T 0 i * U 1 j - T 1 i * U 0 j := by
    rw [n28Cross u a h ha ha1 hh T T sys sys i j,
      n28Cross u a h ha ha1 hh T U sys sys' i j,center 1 j,center 0 j]
  have cols (j : Fin 2) := n28TwoRows _ _ _ _ _ _ _ _ det (eq 0 j) (eq 1 j)
  have same : T = U := by
    apply Matrix.ext
    intro i j
    fin_cases i
    · exact (cols j).1
    · exact (cols j).2
  exact ⟨same,fun i j => congrArg (fun M : Matrix (Fin 2) (Fin 2) (entry77Ring u) => M i j) same,
    congrArg (fun M : Matrix (Fin 2) (Fin 2) (entry77Ring u) => M.map (entry77Endpoint u)) same⟩

#print axioms n28HorizontalPairUnique
end
end Q484.Katz
