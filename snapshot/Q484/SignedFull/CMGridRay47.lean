import Q484.SignedFull.CMGridCrossMultiple46
import Q484.Signed.CMPhysicalIndependent
import Q484.Signed.CMPhysicalFree

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open Filter Topology PowerSeries
open scoped Classical

local instance gridRay47Prime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 6000000 in
theorem cmGridRay47 {I : Type} [Fintype I] {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Fintype (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    [DecidableEq (Col (Σ i, ι i) (PairIndex (Σ i, ι i)))]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (hP : LinearIndependent ℚ (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2))))) :
    let R := fun i => (D i).result g hg ha' h1' h3'
    let P := fun a : Σ i, ι i => (D a.1).isog.φ
      (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2))
    let Q := fun a : Σ i, ι i => ((R a.1).l : K) * (R a.1).q (v a.1 a.2)
    ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ, 0 < m → N ∣ m →
      ∀ i j, ‖cmFibreS E' (m • P i + m • P j) /
        ((m : K)*Q i + (m : K)*Q j)‖ = 1 := by
  intro R P Q
  obtain ⟨n,hn,all⟩ := cm_physical_independent W p K F E' D g hg ha' h1' h3' v hP
  let P₀ := fun a : Σ i, ι i => (D a.1).isog.φ
    (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2))
  let q := fun a : Σ i, ι i => ((R a.1).l : K) * (R a.1).q (v a.1 a.2)
  let chart := Classical.choice (sigma_formal_chart_exists E' h1' h3').choose_spec
  have eq (m : ℕ) (a : Σ i, ι i) : (D a.1).isog.φ
      (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2)) = m • P₀ a := by
    rw [bernardi_short_nsmul,map_nsmul]
  have pts : ∀ m : ℕ, 0 < m → n ∣ m → ∀ a, chart.atPoint ((m : K)*q a) (m • P₀ a) := by
    intro m hm hd a
    obtain ⟨d,good,_⟩ := all m hm hd
    have h := (good a.1 a.2 a.2 _ (.inl rfl)).1
    rw [← eq]
    have he : (m : K)*q a = ((R a.1).l : K) * (R a.1).q (m • v a.1 a.2) := by
      dsimp only [q]
      rw [map_nsmul,nsmul_eq_mul,mul_left_comm]
    rw [he]
    exact h
  have nz (i : Σ i, ι i) : q i ≠ 0 := by
    intro h
    have hi := pts n hn dvd_rfl i
    rw [h,mul_zero] at hi
    obtain ⟨a,b,_,hb,nb,_⟩ := hi
    have e := hb.1.unique (hasSum_single 0 (f := fun k : ℕ => coeff k chart.w * (0 : K)^k)
      (by intro k hk; rw [zero_pow hk,mul_zero]))
    exact nb (by simpa only [pow_zero,mul_one,coeff_zero_eq_constantCoeff,chart.zero_w] using e)
  have free := (cm_physical_free P₀ hP).1
  have useCross : ∀ ray : ∀ i j, q i ≠ q j → q i + q j ≠ 0 →
      ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → ∀ A B, chart.atPoint (z*q i) A → chart.atPoint (z*q j) B →
        chart.atPoint (z*(q i+q j)) (A+B),
      ∃ N : ℕ, 0 < N ∧ ∀ m : ℕ, 0 < m → N ∣ m →
        ∀ i j, ‖cmFibreS E' (m • P₀ i + m • P₀ j) /
          ((m : K)*q i + (m : K)*q j)‖ = 1 := by
    intro ray
    obtain ⟨N,hN,_,cross⟩ := cmGridCrossMultiple46 p.val chart P₀ q n hn pts ray
    exact ⟨N,hN,fun m hm hd i j => cross m hm hd i j
      (cm_sum_nonzero chart h1' h3' P₀ q n hn pts i j (free i j))⟩
  apply useCross
  intro i j ne hsum
  let a := Units.mk0 (q i) (nz i)
  let b := Units.mk0 (q j) (nz j)
  have ab : a ≠ b := fun he => ne (congrArg Units.val he)
  obtain ⟨ox,oy,_,hx,ht,_⟩ := sigmaCanonical_spec h1' h3' chart
  exact cm_sum_germ p.val E' h1' h3' chart
    (sigmaCanonical h1' h3' chart 0 (traceGenericX E'.toAffine))
    (sigmaCanonical h1' h3' chart 0 (traceGenericY E'.toAffine))
    ox oy hx ht a b (Units.mk0 _ hsum) ab (sigma_ray_add h1' h3' chart a b ne hsum).2


#print axioms cmGridRay47
end Q484.Signed
