import Q484.HeightFull.SigmaCocycle

namespace Q484.Height
noncomputable section

def thetaRigid (c : ℂ) (S : ℂ → ℂ) (z : ℂ) := Complex.exp (-c*z^2/2) * S z

def cubeValue (L : ℂ → ℂ) (x y q : ℂ) : ℂ :=
  L x * L y * L q * L (x+y+q) / (L (x+y) * L (x+q) * L (y+q))

theorem thetaRigid_lead (c : ℂ) (S : ℂ → ℂ) (z : ℂ) (hd : DifferentiableAt ℂ S z) :
    sigmaLead (thetaRigid c S) z = Complex.exp (-c*z^2/2) * sigmaLead S z := by
  by_cases hz : S z = 0
  · have h₀ : thetaRigid c S z = 0 := by simp [thetaRigid,hz]
    rw [sigmaLead,if_pos h₀,sigmaLead,if_pos hz]
    have he : DifferentiableAt ℂ (fun x : ℂ => Complex.exp (-c*x^2/2)) z := by fun_prop
    unfold thetaRigid
    rw [deriv_fun_mul he hd,hz,mul_zero,zero_add]
  · have h₀ : thetaRigid c S z ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hz
    rw [sigmaLead,if_neg h₀,sigmaLead,if_neg hz]
    rfl

theorem cubeValue_quadratic (L : ℂ → ℂ) (c x y q : ℂ) :
    cubeValue (fun z => Complex.exp (-c*z^2/2) * L z) x y q = cubeValue L x y q := by
  let e := fun z : ℂ => Complex.exp (-c*z^2/2)
  have he : e x * e y * e q * e (x+y+q) = e (x+y) * e (x+q) * e (y+q) := by
    unfold e
    simp only [← Complex.exp_add]
    congr 1
    ring
  have hn (z) : e z ≠ 0 := Complex.exp_ne_zero _
  change (e x * L x * (e y * L y) * (e q * L q) * (e (x+y+q) * L (x+y+q))) /
    (e (x+y) * L (x+y) * (e (x+q) * L (x+q)) * (e (y+q) * L (y+q))) = _
  rw [show e x * L x * (e y * L y) * (e q * L q) * (e (x+y+q) * L (x+y+q)) =
      (e x * e y * e q * e (x+y+q)) * (L x * L y * L q * L (x+y+q)) by ring,
    show e (x+y) * L (x+y) * (e (x+q) * L (x+q)) * (e (y+q) * L (y+q)) =
      (e (x+y) * e (x+q) * e (y+q)) * (L (x+y) * L (x+q) * L (y+q)) by ring,
    he, mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _))]
  rfl

theorem cubeValue_sigma {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (c x y q : ℂ) :
    cubeValue (sigmaLead (thetaRigid c S)) x y q = sigmaMultiply S x y q := by
  rw [show sigmaLead (thetaRigid c S) = _ from funext (fun z => thetaRigid_lead c S z (h.diff z)),
    cubeValue_quadratic, cubeValue, sigmaMultiply, sigmaInverse, sigmaInverse, sigmaInverse]
  have hq := h.nz q
  have hxy := h.nz (x+y)
  have hxq := h.nz (x+q)
  have hyq := h.nz (y+q)
  have hxyq := h.nz (x+y+q)
  field_simp

#print axioms cubeValue_sigma
end
end Q484.Height
