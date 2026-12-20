import Q484.HeightComplex.PoleTorGauss
namespace Q484.Height
open MarkedProjection MarkedUnit Q484.HeightFull Q484.HeightGrid
set_option maxHeartbeats 1400000
variable {B A F T L G : Type} [AddCommGroup B] [AddCommGroup A] [Field F]
  [AddCommGroup T] [Field L] [AddCommGroup G]

theorem rankArchTorusAtR (D : SigmaExtension A F) (φ : B →+ A) (b : B)
    (p : T →+ B) (κ : p.ker ≃+ Additive Fˣ) (S : B → T) (hs : ∀ c, p (S c) = c)
    (ψ : T →+ D.Point (φ b))
    (proj : ∀ y, (ψ y).base = φ (p y))
    (ker : ∀ a, ψ (κ.symm a).val = ⟨0,a⟩)
    (f : G →+ T) (R a : G) (good : T → Prop)
    (sec : ∀ y, good y → ψ (S (p y)) = D.zeroSection (φ b) (φ (p y)))
    (hi : good (f R)) (hj : good (f a)) (hk : good (f (R+a)))
    (σ : F →+* L) (s m : L) (V : G → L) (hs₀ : s ≠ 0) (hm : m ≠ 0)
    (mu : σ ((D.μ (φ (p (f R))) (φ (p (f a))) (φ b)).toMul : F) = (-m)⁻¹)
    (hv : V (R+a) = V R * V a / (-s*m))
    (χ : G →+ Additive Lˣ)
    (ha : ((χ a).toMul : L) = s * σ (markedCoordinate p κ S hs (f a) : F) / V a)
    (hra : ((χ (R+a)).toMul : L) = s * σ (markedCoordinate p κ S hs (f (R+a)) : F) / V (R+a)) :
    ((χ R).toMul : L) = s * σ (markedCoordinate p κ S hs (f R) : F) / V R := by
  rw [map_add f] at hk hra
  apply mul_right_cancel₀ (χ a).toMul.ne_zero
  rw [← show ((χ (R+a)).toMul : L) = ((χ R).toMul : L) * ((χ a).toMul : L) by
    rw [map_add]; rfl, hra, ha]
  exact hpTorGaussMul D φ b p κ S hs ψ proj ker (f R) (f a) good sec hi hj hk
    σ s m (V R) (V a) (V (R+a)) hs₀ hm mu hv
#print axioms rankArchTorusAtR
end Q484.Height
