import Q484.HeightComplex.PoleTorValue
import Q484.HeightFull.MarkedArchSigma
namespace Q484.Height
open MarkedProjection MarkedUnit Q484.HeightFull Q484.HeightGrid
set_option maxHeartbeats 1400000
variable {B A F T L : Type} [AddCommGroup B] [AddCommGroup A] [Field F]
  [AddCommGroup T] [Field L]

theorem hpTorGaussMul (D : SigmaExtension A F) (φ : B →+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (i j : T) (good : T → Prop)
    (sec : ∀ y, good y → ψ (S (p y)) = D.zeroSection (φ b) (φ (p y)))
    (hi : good i) (hj : good j) (hk : good (i+j))
    (σ : F →+* L) (s m v w u : L) (hs₀ : s ≠ 0) (hm : m ≠ 0)
    (mu : σ ((D.μ (φ (p i)) (φ (p j)) (φ b)).toMul : F) = (-m)⁻¹)
    (hv : u = v*w/(-s*m)) :
    s * σ (markedCoordinate p κ S hs (i+j) : F) / u =
      s * σ (markedCoordinate p κ S hs i : F) / v *
      (s * σ (markedCoordinate p κ S hs j : F) / w) := by
  have eq := hpSigmaTorValue D φ b p κ S hs ψ proj ker
  rw [eq _ (sec _ hk),eq _ (sec _ hi),eq _ (sec _ hj),map_add ψ]
  change s * σ (((ψ i).value.toMul : F) * ((ψ j).value.toMul : F) *
    ((D.μ (ψ i).base (ψ j).base (φ b)).toMul : F)) / u = _
  rw [proj,proj,map_mul,map_mul,mu,hv,div_div_eq_mul_div,div_mul_div_comm]
  congr 1
  field_simp

theorem hpTorGaussMu {τ : F →+* ℂ} {g₂ : F} {x y : A → F} {S : ℂ → ℂ} {log : A → ℂ}
    (d : MarkedArchSigmaData τ g₂ x y S log) (D : SigmaExtension A F)
    (realize : ∀ a b c, τ ((D.μ a b c).toMul : F) = sigmaMultiply S (log a) (log b) (log c))
    (σ : F →+* L) (a b c : A) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a+b ≠ 0) (hbc : b+c ≠ 0) (hac : a+c ≠ 0) (ht : a+b+c ≠ 0)
    (m : L) (h : σ (MarkedArchSigmaData.algebraicSlope g₂ x y a b + MarkedArchSigmaData.algebraicSlope g₂ x y (a+b) c) = m) :
    σ ((D.μ a b c).toMul : F) = (-m)⁻¹ := by
  have e := τ.injective ((realize a b c).trans (d.genericValue a b c ha hb hc hab hbc hac ht))
  rw [e,← h,map_inv₀,map_sub,map_neg,map_add]
  ring

#print axioms hpTorGaussMul
#print axioms hpTorGaussMu
theorem hpTorGaussSlope (σ : F →+* L) (g₂ : F) (x y : A → F) (a b c : A)
    (bi bj bk : F) (xq yq : L) (hx : σ (x c) = xq) (hy : σ (y c) = yq)
    (hne : σ (x (a+b)) ≠ xq)
    (h : MarkedArchSigmaData.algebraicSlope g₂ x y a b = bi + bj - bk) :
    σ (MarkedArchSigmaData.algebraicSlope g₂ x y a b +
      MarkedArchSigmaData.algebraicSlope g₂ x y (a+b) c) =
      σ bi + σ bj - σ bk + (σ (y (a+b))-yq)/(2*(σ (x (a+b))-xq)) := by
  have ne : x (a+b) ≠ x c := fun e => hne ((congrArg σ e).trans hx)
  rw [h,MarkedArchSigmaData.algebraicSlope,if_neg ne]
  simp only [map_add,map_sub,map_div₀,map_mul,map_ofNat,hx,hy]

#print axioms hpTorGaussSlope
end Q484.Height



