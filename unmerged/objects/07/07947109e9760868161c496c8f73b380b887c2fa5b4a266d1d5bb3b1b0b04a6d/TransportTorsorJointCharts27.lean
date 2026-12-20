import Q484.CrystalFull.TransportTorsorJointActual26
import Q484.CrystalFull.TransportTorsorJointShared25
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
universe u
set_option maxHeartbeats 5000000
theorem firstJointCharts27 {O O₂ M M₂ κ K : Type u}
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
    (a : W.CoordinateRing →ₐ[O] R) (c : pdInfinityRing W →ₐ[O] S)
    (sa : Function.Surjective a) (sc : Function.Surjective c)
    (hc : ∀ x, (f (algebraMap O R x) : K) = algebraMap κ K (algebraMap O κ x))
    (hcI : ∀ x, (g (algebraMap O S x) : K) = algebraMap κ K (algebraMap O κ x))
    (hx : (f (a (traceFrobX W)) : K) = i (traceFrobX Y₀))
    (hy : (f (a (traceFrobY W)) : K) = i (traceFrobY Y₀))
    (ht : (g (c (traceFrobT W)) : K) = j (traceFrobT Y₀))
    (hz : (g (c (traceFrobZ W)) : K) = j (traceFrobZ Y₀))
    (bR : S) (eR dR : R)
    (W₂ : WeierstrassCurve.Affine O₂) (eq₂ : W₂.map (algebraMap O₂ κ) = Y₀)
    (a₂ : W₂.CoordinateRing →ₐ[O₂] R₂) (c₂ : pdInfinityRing W₂ →ₐ[O₂] S₂)
    (sa₂ : Function.Surjective a₂) (sc₂ : Function.Surjective c₂)
    (hc₂ : ∀ x, (f₂ (algebraMap O₂ R₂ x) : K) = algebraMap κ K (algebraMap O₂ κ x))
    (hcI₂ : ∀ x, (g₂ (algebraMap O₂ S₂ x) : K) = algebraMap κ K (algebraMap O₂ κ x))
    (hx₂ : (f₂ (a₂ (traceFrobX W₂)) : K) = i (traceFrobX Y₀))
    (hy₂ : (f₂ (a₂ (traceFrobY W₂)) : K) = i (traceFrobY Y₀))
    (ht₂ : (g₂ (c₂ (traceFrobT W₂)) : K) = j (traceFrobT Y₀))
    (hz₂ : (g₂ (c₂ (traceFrobZ W₂)) : K) = j (traceFrobZ Y₀))
    (bR₂ : S₂) (eR₂ dR₂ : R₂)
    [Y₀.IsElliptic] {F : Type u} [Field F] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    [Algebra.IsAlgebraic (ZMod p) F] (ρ : O →+* F) (sur : Function.Surjective ρ)
    (ι : F →+* κ) (hρ : algebraMap O κ = ι.comp ρ) (s : Finset O) (ζ : F)
    (hd : f dR = f₂ dR₂) (hb : g bR = g₂ bR₂) (he : f eR = f₂ eR₂) :
    ∃ (b : pdInfinityRing W) (e d : W.CoordinateRing)
      (b₂ : pdInfinityRing W₂) (e₂ d₂ : W₂.CoordinateRing),
      c b = bR ∧ a e = eR ∧ a d = dR ∧ c₂ b₂ = bR₂ ∧ a₂ e₂ = eR₂ ∧ a₂ d₂ = dR₂ ∧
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
  obtain ⟨b,eb⟩ := sc bR
  obtain ⟨e,ee⟩ := sa eR
  obtain ⟨d,ed⟩ := sa dR
  let r := (A.val.toRingHom.comp f).comp a.toRingHom
  let t := (B.val.toRingHom.comp g).comp c.toRingHom
  have hr (x : O) : r (algebraMap O W.CoordinateRing x) = algebraMap κ K (algebraMap O κ x) := by
    change (f (a (algebraMap O W.CoordinateRing x)) : K) = _
    rw [a.commutes,hc]
  have hu (x : O) : t (algebraMap O (pdInfinityRing W) x) = algebraMap κ K (algebraMap O κ x) := by
    change (g (c (algebraMap O (pdInfinityRing W) x)) : K) = _
    rw [c.commutes,hcI]
  obtain ⟨b₂,eb₂⟩ := sc₂ bR₂
  obtain ⟨e₂,ee₂⟩ := sa₂ eR₂
  obtain ⟨d₂,ed₂⟩ := sa₂ dR₂
  let r₂ := (A.val.toRingHom.comp f₂).comp a₂.toRingHom
  let t₂ := (B.val.toRingHom.comp g₂).comp c₂.toRingHom
  have hr₂ (x : O₂) : r₂ (algebraMap O₂ W₂.CoordinateRing x) = algebraMap κ K (algebraMap O₂ κ x) := by
    change (f₂ (a₂ (algebraMap O₂ W₂.CoordinateRing x)) : K) = _
    rw [a₂.commutes,hc₂]
  have hu₂ (x : O₂) : t₂ (algebraMap O₂ (pdInfinityRing W₂) x) = algebraMap κ K (algebraMap O₂ κ x) := by
    change (g₂ (c₂ (algebraMap O₂ (pdInfinityRing W₂) x)) : K) = _
    rw [c₂.commutes,hcI₂]
  refine ⟨b,e,d,b₂,e₂,d₂,eb,ee,ed,eb₂,ee₂,ed₂,?_⟩
  exact firstJointActual26 (p:=p) y y₂ Y f g f₂ g₂ compat compat₂ Y₀ i j hi hj
    W eq r t hr hu hx hy ht hz b e d bR eR dR
    (congrArg (B.val.toRingHom.comp g) eb) (congrArg (A.val.toRingHom.comp f) ee)
    (congrArg (A.val.toRingHom.comp f) ed)
    W₂ eq₂ r₂ t₂ hr₂ hu₂ hx₂ hy₂ ht₂ hz₂ b₂ e₂ d₂ bR₂ eR₂ dR₂
    (congrArg (B.val.toRingHom.comp g₂) eb₂) (congrArg (A.val.toRingHom.comp f₂) ee₂)
    (congrArg (A.val.toRingHom.comp f₂) ed₂) ρ sur ι hρ s ζ hd hb he
#print axioms firstJointCharts27
end Q484.Crystal.NeroFirstCopy
