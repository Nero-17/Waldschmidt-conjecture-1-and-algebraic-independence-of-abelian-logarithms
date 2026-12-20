import Q484.MixedFull.JetProductSeries
import Q484.MixedFull.ProductJet
import Q484.FourierCut.JetValue

namespace Q484.Mixed
open Q484.FourierCut Q484.Arch Q484.Smooth MvPolynomial Filter Topology
open scoped Classical
variable {d J : ℕ} {F V A : Type} [Field F] [DecidableEq A]

theorem productAnalytic (τ : F →+* ℂ) (x : V → F)
    (P Q : (Fin d → ℕ) → MvPolynomial V F)
    (v : Fin d → Fin d → ℂ) (y : Fin d → ℂ)
    (f g : (Fin d → ℂ) → ℂ)
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y)
    (hp : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun k => τ (eval x (P k)) * ∏ i, z i ^ k i) (f (y + ∑ i, z i • v i)))
    (hq : ∀ᶠ z in 𝓝 (0 : Fin d → ℂ),
      HasSum (fun k => τ (eval x (Q k)) * ∏ i, z i ^ k i) (g (y + ∑ i, z i • v i)))
    (k : Fin d → ℕ) :
    τ (eval x (jetConvolution P Q k)) =
      holoMultiDeriv v k (f*g) y / ∏ i, ((k i).factorial : ℂ) := by
  symm
  refine (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))).mpr ?_
  · exact_mod_cast (Nat.factorial_pos (k i)).ne'
  refine holoMultiDeriv_eq_coeff (fun j => τ (eval x (jetConvolution P Q j))) v y (hf.mul hg) ?_ k
  filter_upwards [hp,hq] with z h₁ h₂
  refine (jetConvolution_hasSum τ (fun j => eval x (P j)) (fun j => eval x (Q j)) z h₁ h₂).congr_fun ?_
  intro j
  simp only [jetConvolution, map_sum, map_mul]

theorem evalProductJet (x : V → F) (P : A → (Fin d → ℕ) → MvPolynomial V F) :
    (productJet J P).map (eval x) = productJet J (fun y j => eval x (P y j)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, productJet, shiftedJet, Matrix.of_apply]
  split <;> simp

#print axioms productAnalytic
end Q484.Mixed
