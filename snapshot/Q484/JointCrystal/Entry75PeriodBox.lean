import Mathlib
namespace Q484.JointCrystal
open Set
set_option maxHeartbeats 1000000

def entry75PeriodBox (a b : ℂ) := {z : ℂ | ∃ x y : ℝ, |x| < 1 ∧ |y| < 1 ∧ z=x*a+y*b}

private noncomputable def boxMap (a b : ℂ) : (ℝ × ℝ) →ₗ[ℝ] ℂ where
  toFun p := p.1*a + p.2*b
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [Complex.real_smul]; ring

private theorem boxInj (a b : ℂ) (orient : (a/b).im ≠ 0) :
    Function.Injective (boxMap a b) := by
  have hb : b ≠ 0 := by intro h; simp [h] at orient
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨x,y⟩ h
  change (x:ℂ)*a + (y:ℂ)*b = 0 at h
  have he : (x:ℂ)*(a/b) + (y:ℂ) = 0 := by
    rw [← mul_div_assoc, ← mul_div_cancel_right₀ (y:ℂ) hb, ← add_div, h, zero_div]
  have hx := congrArg Complex.im he
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,add_zero,Complex.zero_im] at hx
  have ex := (mul_eq_zero.mp hx).resolve_right orient
  simp [ex] at he
  simp [ex,he]

private theorem boxImage (a b : ℂ) :
    entry75PeriodBox a b = boxMap a b '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1) := by
  ext z
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    exact ⟨(x,y),⟨abs_lt.mp hx, abs_lt.mp hy⟩,h.symm⟩
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x,y,abs_lt.mpr hx,abs_lt.mpr hy,rfl⟩

theorem entry75PeriodBox_convex (a b : ℂ) : Convex ℝ (entry75PeriodBox a b) := by
  rw [boxImage]
  exact ((convex_Ioo _ _).prod (convex_Ioo _ _)).linear_image _

theorem entry75PeriodBox_open (a b : ℂ) (orient : 0 < (a/b).im) :
    IsOpen (entry75PeriodBox a b) := by
  rw [boxImage]
  have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := boxMap a b) (by simp [Module.finrank_prod])).mp (boxInj a b orient.ne')
  exact (boxMap a b).toContinuousLinearMap.isOpenMap bij _ (isOpen_Ioo.prod isOpen_Ioo)

private theorem boxInt (a b : ℂ) (orient : (a/b).im ≠ 0) (z : ℂ)
    (hz : z ∈ entry75PeriodBox a b) (m n : ℤ) (h : z = m*a+n*b) : z = 0 := by
  obtain ⟨x,y,hx,hy,eq⟩ := hz
  have hh : (x,y) = ((m:ℝ),(n:ℝ)) := by
    apply boxInj a b orient
    change (x:ℂ)*a + (y:ℂ)*b = ((m:ℝ):ℂ)*a + ((n:ℝ):ℂ)*b
    push_cast
    exact eq.symm.trans h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  have hm : |m| < 1 := by exact_mod_cast hx
  have hn : |n| < 1 := by exact_mod_cast hy
  rw [abs_lt] at hm hn
  simp [show m = 0 by omega, show n = 0 by omega] at h
  exact h

theorem entry75BoxUnique (Λ : ℤ × ℤ →+ ℂ) (orient : 0 < (Λ (1,0) / Λ (0,1)).im)
    (z : ℂ) (hz : z ∈ entry75PeriodBox (Λ (1,0)) (Λ (0,1))) (h : z ∈ Set.range Λ) : z = 0 := by
  obtain ⟨⟨m,n⟩,rfl⟩ := h
  apply boxInt _ _ orient.ne' _ hz m n
  conv_lhs => rw [show (m,n) = m • ((1,0):ℤ × ℤ) + n • ((0,1):ℤ × ℤ) by ext <;> simp]
  rw [map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]

theorem entry75PeriodPrimitive (a b : ℂ) (orient : 0 < (a/b).im)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (entry75PeriodBox a b)) :
    ∃ H : ℂ → ℂ, ∀ z ∈ entry75PeriodBox a b, HasDerivAt H (f z) z := by
  have ho := entry75PeriodBox_open a b orient
  let ω := (ContinuousLinearMap.mul ℂ ℂ) ∘ f
  have hd (z : ℂ) (hz : z ∈ entry75PeriodBox a b) :
      HasFDerivAt ω (((ContinuousLinearMap.mul ℂ ℂ).comp
        (fderiv ℂ f z)).restrictScalars ℝ) z :=
    ((ContinuousLinearMap.mul ℂ ℂ).hasFDerivAt.comp z
      (hf.differentiableAt (ho.mem_nhds hz)).hasFDerivAt).restrictScalars ℝ
  obtain ⟨H,hH⟩ := (entry75PeriodBox_convex a b).exists_forall_hasFDerivAt_of_fderiv_symmetric
    (ω := ω) ho (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (by
      intro z hz x y
      rw [(hd z hz).fderiv]
      change fderiv ℂ f z x * y = fderiv ℂ f z y * x
      rw [show fderiv ℂ f z x = x * (fderiv ℂ f z 1) by
            simpa using (fderiv ℂ f z).map_smul x (1:ℂ),
          show fderiv ℂ f z y = y * (fderiv ℂ f z 1) by
            simpa using (fderiv ℂ f z).map_smul y (1:ℂ)]
      ring)
  exact ⟨H,fun z hz => by simpa [ω] using (hH z hz).hasDerivAt⟩

theorem entry75PeriodBox_not_lattice (L : PeriodPair) {z : ℂ}
    (hz : z ∈ entry75PeriodBox L.ω₁ L.ω₂) (ne : z ≠ 0) : z ∉ L.lattice := by
  intro h
  obtain ⟨a,b,hi⟩ := L
  obtain ⟨m,n,hmn⟩ := (⟨a,b,hi⟩ : PeriodPair).mem_lattice.mp h
  apply ne
  apply boxInt a b _ z hz m n hmn.symm
  intro he
  have hb : b ≠ 0 := by simpa using hi.ne_zero 1
  have ha : ((a/b).re : ℂ)*b = a := by
    have hh : ((a/b).re : ℂ) = a/b := by
      apply Complex.ext <;> simp [he]
    rw [hh,div_mul_cancel₀ _ hb]
  have hh := Fintype.linearIndependent_iff.mp hi ![1,-(a/b).re] (by
    simp [Fin.sum_univ_two,Complex.real_smul,ha]) 0
  simpa using hh

#print axioms entry75PeriodPrimitive
#print axioms entry75BoxUnique
end Q484.JointCrystal
