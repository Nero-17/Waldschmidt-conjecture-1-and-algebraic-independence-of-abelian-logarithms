import Q484.CrystalFull.TransportTorsorJointCurve26
import Q484.CrystalFull.TransportTorsorJointShared25
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 5000000
theorem firstJointActual26 {O O₂ M M₂ κ K : Type u}
    [CommRing O] [CommRing O₂] [Field M] [Field M₂] [Field κ] [Field K]
    [Algebra O M] [Algebra O₂ M₂] [Algebra κ K]
    {R S : Subalgebra O M} {R₂ S₂ : Subalgebra O₂ M₂} {A B : Subalgebra κ K}
    (y : M) (y₂ : M₂) (Y : K) (f : R →+* A) (g : S →+* B)
    (f₂ : R₂ →+* A) (g₂ : S₂ →+* B)
    (compat : ∀ (n : ℕ) (a : R) (b : S), (a : M) = y ^ n * (b : M) →
      (f a : K) = Y ^ n * (g b : K))
    (compat₂ : ∀ (n : ℕ) (a : R₂) (b : S₂), (a : M₂) = y₂ ^ n * (b : M₂) →
      (f₂ a : K) = Y ^ n * (g₂ b : K))
    [Algebra O κ] [Algebra O₂ κ]
    (Y₀ : WeierstrassCurve.Affine κ)
    (i : Y₀.CoordinateRing →ₐ[κ] K) (j : pdInfinityRing Y₀ →ₐ[κ] K)
    (hi : Function.Injective i) (hj : Function.Injective j)

    (W : WeierstrassCurve.Affine O) (eq : W.map (algebraMap O κ) = Y₀)
    (r : W.CoordinateRing →+* K) (t : pdInfinityRing W →+* K)
    (hc : ∀ x, r (algebraMap O W.CoordinateRing x) = algebraMap κ K (algebraMap O κ x))
    (hcI : ∀ x, t (algebraMap O (pdInfinityRing W) x) = algebraMap κ K (algebraMap O κ x))
    (hx : r (traceFrobX W) = i (traceFrobX Y₀))
    (hy : r (traceFrobY W) = i (traceFrobY Y₀))
    (ht : t (traceFrobT W) = j (traceFrobT Y₀))
    (hz : t (traceFrobZ W) = j (traceFrobZ Y₀))
    (b : pdInfinityRing W) (e d : W.CoordinateRing)
    (bR : S) (eR dR : R)
    (rb : t b = (g bR : K))
    (re : r e = (f eR : K))
    (rd : r d = (f dR : K))

    (W₂ : WeierstrassCurve.Affine O₂) (eq₂ : W₂.map (algebraMap O₂ κ) = Y₀)
    (r₂ : W₂.CoordinateRing →+* K) (t₂ : pdInfinityRing W₂ →+* K)
    (hc₂ : ∀ x, r₂ (algebraMap O₂ W₂.CoordinateRing x) = algebraMap κ K (algebraMap O₂ κ x))
    (hcI₂ : ∀ x, t₂ (algebraMap O₂ (pdInfinityRing W₂) x) = algebraMap κ K (algebraMap O₂ κ x))
    (hx₂ : r₂ (traceFrobX W₂) = i (traceFrobX Y₀))
    (hy₂ : r₂ (traceFrobY W₂) = i (traceFrobY Y₀))
    (ht₂ : t₂ (traceFrobT W₂) = j (traceFrobT Y₀))
    (hz₂ : t₂ (traceFrobZ W₂) = j (traceFrobZ Y₀))
    (b₂ : pdInfinityRing W₂) (e₂ d₂ : W₂.CoordinateRing)
    (bR₂ : S₂) (eR₂ dR₂ : R₂)
    (rb₂ : t₂ b₂ = (g₂ bR₂ : K))
    (re₂ : r₂ e₂ = (f₂ eR₂ : K))
    (rd₂ : r₂ d₂ = (f₂ dR₂ : K))

    [Y₀.IsElliptic] {F : Type u} [Field F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] (ρ : O →+* F) (sur : Function.Surjective ρ)
    (ι : F →+* κ) (hρ : algebraMap O κ = ι.comp ρ) (s : Finset O) (ζ : F)
    (hd : f dR = f₂ dR₂) (hb : g bR = g₂ bR₂) (he : f eR = f₂ eR₂) :
    ∃ k : Subfield κ, Finite k ∧ Function.Surjective (transportPreimageMap (ι.comp ρ) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (ι.comp ρ) k) ∧ ι ζ ∈ k ∧
      ∃ (Y : WeierstrassCurve.Affine k), Y.IsElliptic ∧
      W.map (algebraMap O κ) = Y.map (algebraMap k κ) ∧
      W₂.map (algebraMap O₂ κ) = Y.map (algebraMap k κ) ∧
    ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing),
    ∃ v : Fin 4 → MvPolynomial (Fin 2) k, firstFourEval25 Y B E D v ∧
      firstFourEval25 (W.map (algebraMap O κ)) ((traceCurveExtension W κ).infinity b)
        ((traceCurveExtension W κ).affine e) ((traceCurveExtension W κ).affine d)
        (fun i => map (algebraMap k κ) (v i)) ∧
      firstFourEval25 (W₂.map (algebraMap O₂ κ)) ((traceCurveExtension W₂ κ).infinity b₂)
        ((traceCurveExtension W₂ κ).affine e₂) ((traceCurveExtension W₂ κ).affine d₂)
        (fun i => map (algebraMap k κ) (v i)) := by
  have joint := firstJointShared25 y y₂ Y f g f₂ g₂ compat compat₂ Y₀ i j hi hj
    W eq r t hc hcI hx hy ht hz b e d bR eR dR rb re rd
    W₂ eq₂ r₂ t₂ hc₂ hcI₂ hx₂ hy₂ ht₂ hz₂ b₂ e₂ d₂ bR₂ eR₂ dR₂ rb₂ re₂ rd₂ hd hb he
  have hne : (W.map (algebraMap O κ)).Δ ≠ 0 := by
    rw [eq]
    exact (WeierstrassCurve.IsElliptic.isUnit (W:=Y₀)).ne_zero
  exact firstJointCurve26 (p:=p) ρ sur ι hρ s ζ W W₂ b e d b₂ e₂ d₂
    (eq.trans eq₂.symm) hne joint
#print axioms firstJointActual26
end Q484.Crystal.NeroFirstCopy

