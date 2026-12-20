import Q484.CrystalFull.TransportAvoidKernelAt
import Q484.Crystal.Chord

namespace Q484.Crystal.TransportAt
variable {O M k : Type*} [CommRing O] [Field M] [Field k] [Algebra O M]
    {R : Subalgebra O M} {v : R →+* k}
    {W : WeierstrassCurve M} {E : WeierstrassCurve k}
    {x y u w r s : M} {a b i j t z : k}

theorem cancel {x y : M} {a b : k} (h : TransportAt v (x*y) (a*b))
    (g : TransportAt v y b) (hb : b ≠ 0) : TransportAt v x a := by
  simpa only [mul_div_cancel_right₀ _ (g.ne hb),mul_div_cancel_right₀ _ hb] using h.div g hb

theorem chord (h₁ : TransportAt v W.a₁ E.a₁) (h₂ : TransportAt v W.a₂ E.a₂)
    (h₃ : TransportAt v W.a₃ E.a₃)
    (hx : TransportAt v x a) (hy : TransportAt v y b)
    (hu : TransportAt v u i) (hw : TransportAt v w j)
    (h : chordEquations W x y u w r s) (g : chordEquations E a b i j t z)
    (hne : a ≠ i) : TransportAt v r t ∧ TransportAt v s z := by
  have hr : TransportAt v (r + W.a₂ + x + u) (t + E.a₂ + a + i) := by
    apply cancel _ ((hx.sub hu).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hne))
    rw [h.1,g.1]
    exact ((hy.sub hw).pow 2).add ((h₁.mul (hy.sub hw)).mul (hx.sub hu))
  have H : TransportAt v r t := by simpa using ((hr.sub hu).sub hx).sub h₂
  have hs : TransportAt v (s+y+W.a₁*r+W.a₃) (z+b+E.a₁*t+E.a₃) := by
    apply cancel _ (hx.sub hu) (sub_ne_zero.mpr hne)
    rw [h.2,g.2]
    exact (hy.sub hw).mul (hx.sub H)
  exact ⟨H,by simpa using ((hs.sub h₃).sub (h₁.mul H)).sub hy⟩

theorem infinity {c : M} {l : k} (hc : TransportAt v c l)
    (h₁ : TransportAt v W.a₁ E.a₁) (h₂ : TransportAt v W.a₂ E.a₂)
    (h₃ : TransportAt v W.a₃ E.a₃)
    (hx : TransportAt v x a) (hy : TransportAt v y b)
    (hu : TransportAt v u a) (hw : TransportAt v w j)
    (h : chordEquations W x y u w r s) (hne : b ≠ j) :
    TransportAt v (r/(s-c)) 0 ∧ TransportAt v (s-c)⁻¹ 0 := by
  have dx : TransportAt v (x-u) 0 := by simpa using hx.sub hu
  have hr : TransportAt v (r*(x-u)^2) ((b-j)^2) := by
    have e : r*(x-u)^2 = (y-w)^2 + W.a₁*(y-w)*(x-u) - (W.a₂+x+u)*(x-u)^2 := by
      linear_combination h.1
    rw [e]
    simpa using (((hy.sub hw).pow 2).add ((h₁.mul (hy.sub hw)).mul dx)).sub
      (((h₂.add hx).add hu).mul (dx.pow 2))
  have hs : TransportAt v ((s-c)*(x-u)^3) ((b-j)*(0-(b-j)^2)) := by
    have e : (s-c)*(x-u)^3 = (y-w)*(x*(x-u)^2-r*(x-u)^2) -
        (y+W.a₃+c)*(x-u)^3 - W.a₁*(r*(x-u)^2)*(x-u) := by
      linear_combination (x-u)^2 * h.2
    rw [e]
    simpa using (((hy.sub hw).mul ((hx.mul (dx.pow 2)).sub hr)).sub
      (((hy.add h₃).add hc).mul (dx.pow 3))).sub ((h₁.mul hr).mul dx)
  have hn := sub_ne_zero.mpr hne
  have hn' := mul_ne_zero hn (sub_ne_zero.mpr (Ne.symm (pow_ne_zero 2 hn)))
  have hn'' := right_ne_zero_of_mul (hs.ne hn')
  have hrt := (hr.mul dx).div hs hn'
  rw [mul_assoc,← pow_succ,mul_div_mul_right _ _ hn'',mul_zero,zero_div] at hrt
  refine ⟨hrt,?_⟩
  have hst := (dx.pow 3).div hs hn'
  have eq := mul_div_mul_right (1 : M) (s-c) hn''
  rw [one_mul,one_div] at eq
  rw [eq] at hst
  simpa using hst

#print axioms infinity
end Q484.Crystal.TransportAt
