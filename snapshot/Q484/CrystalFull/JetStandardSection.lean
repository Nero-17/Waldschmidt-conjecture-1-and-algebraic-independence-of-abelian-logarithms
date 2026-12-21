import Q484.CrystalFull.JetStandardRates

namespace Q484.CrystalFull
variable {σ F K Ω G : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]

noncomputable def jetStandardSection (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (D : Derivation K Ω Ω) (ι : PowerSeries K →ₐ[K] Ω)
    (inj : Function.Injective ι)
    (diff : ∀ f, D (ι f) = ι (PowerSeries.derivative f))
    (P : G → JetPoint Ω)
    (curve : ∀ U, U ≠ 0 → (P U).y^2 = 4*(P U).x^3-
      2*ι (jetStandardBase (σ := σ) φ A B h).c*(P U).x-ι (jetStandardBase (σ := σ) φ A B h).B)
    (chord : ∀ U V, U ≠ 0 → V ≠ 0 → U ≠ V → U ≠ -V →
      ∃ a, JetChord (P U) (P V) (P (U+V)) a)
    (nz : ∀ U, (2 : ℕ) • U ≠ 0 → (P U).y ≠ 0)
    (n m : ℕ) (hn : 0 < n) (hm : Odd m) (hc : Nat.Coprime m n)
    (T S : G) (hT : n • T = 0) (hS : m • S = 0) (ht : T ≠ 0) (hs : S ≠ 0)
    (x y b : PowerSeries K)
    (hx : ι x = (P T).x) (hy : ι y = (P T).y) (hb : ι b = (P T).b) :
    let r := jetStandardBase (σ := σ) φ A B h
    JetMarkedSection K Ω G x y b r.c r.B r.α r.β := by
  have rates := jetStandard_rates (σ := σ) φ A B h D ι diff
  exact ⟨D,ι.toRingHom,inj,diff,rates.1,P,curve,chord,nz,n,m,hn,hm,hc,
    T,S,hT,hS,ht,hs,hx,hy,hb,rates.2.1,rates.2.2⟩

end Q484.CrystalFull
