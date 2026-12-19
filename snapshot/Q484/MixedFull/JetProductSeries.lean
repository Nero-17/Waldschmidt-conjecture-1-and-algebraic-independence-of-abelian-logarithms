import Q484.MixedFull.JetConvolution
import Q484.MixedFull.TorusJet
import Q484.Readout.JetConvolution
import Q484.Readout.StationSeries

namespace Q484.Mixed
open scoped Classical
attribute [local instance] Q484.Readout.jetAntidiagonal
variable {d : ℕ} {F T : Type} [Field F]

theorem jetConvolution_eq_readout (a b : (Fin d → ℕ) → F) (k : Fin d → ℕ) :
    jetConvolution a b k = Q484.Readout.jetConvolution a b k := by
  unfold jetConvolution Q484.Readout.jetConvolution
  refine Finset.sum_bij (fun i _ => (k-i,i)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (tsub_add_cancel_of_le (Finset.mem_Iic.mp hi))
  · intro i _ j _ h
    exact congrArg Prod.snd h
  · rintro ⟨u,v⟩ huv
    have h : u + v = k := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    subst k
    exact ⟨v, Finset.mem_Iic.mpr le_add_self, Prod.ext (add_tsub_cancel_right u v) rfl⟩

theorem jetConvolution_hasSum (σ : F →+* ℂ) (a b : (Fin d → ℕ) → F)
    (w : Fin d → ℂ) {x y : ℂ}
    (ha : HasSum (fun k => σ (a k) * ∏ i, w i ^ k i) x)
    (hb : HasSum (fun k => σ (b k) * ∏ i, w i ^ k i) y) :
    HasSum (fun k => σ (jetConvolution a b k) * ∏ i, w i ^ k i) (x*y) := by
  simp only [jetConvolution_eq_readout]
  exact Q484.Readout.jetConvolution_hasSum σ a b w ha hb

variable [Fintype T]

theorem torusJet_hasSum (σ : F →+* ℂ) (y : T → Fˣ) (a : T → ℤ) (v : Fin d → F)
    (w : Fin d → ℂ) :
    HasSum (fun k => σ (torusJet y a v k) * ∏ i, w i ^ k i)
      ((∏ t, σ (y t : F) ^ a t) * Complex.exp (∑ i, σ (v i) * w i)) := by
  simpa only [torusJet, map_mul, map_prod, map_zpow₀, map_div₀, map_pow, map_natCast,
    Q484.Smooth.stationJetCoeff, Complex.ofReal_one, one_pow, mul_one, one_mul] using
    Q484.Readout.stationSeries (fun _ : Unit => ∏ t, σ (y t : F) ^ a t)
      (fun _ i => σ (v i)) () 1 w

theorem jetConvolution_torus_hasSum (σ : F →+* ℂ) (b : (Fin d → ℕ) → F)
    (y : T → Fˣ) (a : T → ℤ) (v : Fin d → F) (w : Fin d → ℂ) {x : ℂ}
    (hb : HasSum (fun k => σ (b k) * ∏ i, w i ^ k i) x) :
    HasSum (fun k => σ (jetConvolution b (torusJet y a v) k) * ∏ i, w i ^ k i)
      (x * ((∏ t, σ (y t : F) ^ a t) * Complex.exp (∑ i, σ (v i) * w i))) :=
  jetConvolution_hasSum σ b _ w hb (torusJet_hasSum σ y a v w)

end Q484.Mixed
