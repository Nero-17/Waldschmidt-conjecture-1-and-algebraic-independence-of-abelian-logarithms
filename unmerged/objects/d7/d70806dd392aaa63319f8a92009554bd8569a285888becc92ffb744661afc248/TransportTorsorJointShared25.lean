import Q484.CrystalFull.TransportTorsorJointReduction25
import Q484.CrystalFull.TransportTorsorReadShared25
namespace Q484.Crystal.NeroFirstCopy
universe u
set_option maxHeartbeats 3500000
theorem firstJointShared25 {O O₂ M M₂ k K : Type u}
    [CommRing O] [CommRing O₂] [Field M] [Field M₂] [Field k] [Field K]
    [Algebra O M] [Algebra O₂ M₂] [Algebra k K]
    {R S : Subalgebra O M} {R₂ S₂ : Subalgebra O₂ M₂} {A B : Subalgebra k K}
    (y : M) (y₂ : M₂) (Y : K) (f : R →+* A) (g : S →+* B)
    (f₂ : R₂ →+* A) (g₂ : S₂ →+* B)
    (compat : ∀ (n : ℕ) (a : R) (b : S), (a : M) = y ^ n * (b : M) →
      (f a : K) = Y ^ n * (g b : K))
    (compat₂ : ∀ (n : ℕ) (a : R₂) (b : S₂), (a : M₂) = y₂ ^ n * (b : M₂) →
      (f₂ a : K) = Y ^ n * (g₂ b : K))
    [Algebra O k] [Algebra O₂ k]
    (Y₀ : WeierstrassCurve.Affine k)
    (i : Y₀.CoordinateRing →ₐ[k] K) (j : pdInfinityRing Y₀ →ₐ[k] K)
    (hi : Function.Injective i) (hj : Function.Injective j)

    (W : WeierstrassCurve.Affine O) (eq : W.map (algebraMap O k) = Y₀)
    (r : W.CoordinateRing →+* K) (t : pdInfinityRing W →+* K)
    (hc : ∀ x, r (algebraMap O W.CoordinateRing x) = algebraMap k K (algebraMap O k x))
    (hcI : ∀ x, t (algebraMap O (pdInfinityRing W) x) = algebraMap k K (algebraMap O k x))
    (hx : r (traceFrobX W) = i (traceFrobX Y₀))
    (hy : r (traceFrobY W) = i (traceFrobY Y₀))
    (ht : t (traceFrobT W) = j (traceFrobT Y₀))
    (hz : t (traceFrobZ W) = j (traceFrobZ Y₀))
    (b : pdInfinityRing W) (e d : W.CoordinateRing)
    (bR : S) (eR dR : R)
    (rb : t b = (g bR : K))
    (re : r e = (f eR : K))
    (rd : r d = (f dR : K))

    (W₂ : WeierstrassCurve.Affine O₂) (eq₂ : W₂.map (algebraMap O₂ k) = Y₀)
    (r₂ : W₂.CoordinateRing →+* K) (t₂ : pdInfinityRing W₂ →+* K)
    (hc₂ : ∀ x, r₂ (algebraMap O₂ W₂.CoordinateRing x) = algebraMap k K (algebraMap O₂ k x))
    (hcI₂ : ∀ x, t₂ (algebraMap O₂ (pdInfinityRing W₂) x) = algebraMap k K (algebraMap O₂ k x))
    (hx₂ : r₂ (traceFrobX W₂) = i (traceFrobX Y₀))
    (hy₂ : r₂ (traceFrobY W₂) = i (traceFrobY Y₀))
    (ht₂ : t₂ (traceFrobT W₂) = j (traceFrobT Y₀))
    (hz₂ : t₂ (traceFrobZ W₂) = j (traceFrobZ Y₀))
    (b₂ : pdInfinityRing W₂) (e₂ d₂ : W₂.CoordinateRing)
    (bR₂ : S₂) (eR₂ dR₂ : R₂)
    (rb₂ : t₂ b₂ = (g₂ bR₂ : K))
    (re₂ : r₂ e₂ = (f₂ eR₂ : K))
    (rd₂ : r₂ d₂ = (f₂ dR₂ : K))

    (hd : f dR = f₂ dR₂) (hb : g bR = g₂ bR₂) (he : f eR = f₂ eR₂) :
    HEq ((traceCurveExtension W k).infinity b) ((traceCurveExtension W₂ k).infinity b₂) ∧
    HEq ((traceCurveExtension W k).affine e) ((traceCurveExtension W₂ k).affine e₂) ∧
    HEq ((traceCurveExtension W k).affine d) ((traceCurveExtension W₂ k).affine d₂) := by
  obtain ⟨red,red₂,ra,ri,ra₂,ri₂,common⟩ :=
    firstJointReduction25 y y₂ Y f g f₂ g₂ compat compat₂
  obtain ⟨cb,ce,cd⟩ := common dR eR bR dR₂ eR₂ bR₂ hd hb he
  rw [ri,ri₂,← rb,← rb₂] at cb
  rw [ra,ra₂,← re,← re₂] at ce
  rw [ra,ra₂,← rd,← rd₂] at cd
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,ex,sx⟩ := firstReadInfinity W Y₀ eq t j hcI ht hz b
    obtain ⟨z,ez,sz⟩ := firstReadInfinity W₂ Y₀ eq₂ t₂ j hcI₂ ht₂ hz₂ b₂
    exact ex.trans ((heq_of_eq (hj (sx.trans (cb.trans sz.symm)))).trans ez.symm)
  · obtain ⟨x,ex,sx⟩ := firstReadAffine W Y₀ eq r i hc hx hy e
    obtain ⟨z,ez,sz⟩ := firstReadAffine W₂ Y₀ eq₂ r₂ i hc₂ hx₂ hy₂ e₂
    exact ex.trans ((heq_of_eq (hi (sx.trans (ce.trans sz.symm)))).trans ez.symm)
  · obtain ⟨x,ex,sx⟩ := firstReadAffine W Y₀ eq r i hc hx hy d
    obtain ⟨z,ez,sz⟩ := firstReadAffine W₂ Y₀ eq₂ r₂ i hc₂ hx₂ hy₂ d₂
    exact ex.trans ((heq_of_eq (hi (sx.trans (cd.trans sz.symm)))).trans ez.symm)
#print axioms firstJointShared25
end Q484.Crystal.NeroFirstCopy
