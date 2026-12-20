import Q484.HeightFull.LongFiniteIndex
import Q484.HeightFull.VectorDiskHom
import Q484.HeightFull.LongDiskShrink
namespace Q484.HeightDisk
open scoped Classical
open PowerSeries Filter
set_option maxHeartbeats 2400000
theorem simultaneousDiskMultiple {V : Type} [Finite V] (ok : V → ℕ → Prop)
    (localOk : ∀ v, ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ok v n) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∀ v, ok v n := by
  classical
  letI := Fintype.ofFinite V
  choose m hm h using localOk
  exact ⟨∏ v, m v,Finset.prod_pos (fun v _ => hm v),fun n hn v =>
    h v n (dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ v)) hn)⟩

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem vectorDiskMultiple {G U I : Type} [AddCommGroup G] [AddCommGroup U]
    {p : ℕ} (H : AddSubgroup G) (e : parameterDisk p K ≃+ H) (π : U →+ G)
    (b : U → K) (ζ : parameterDisk p K → K)
    (f : H.comap π →+ K)
    (hf : ∀ (P : H.comap π) (r : parameterDisk p K), π P.val = (e r).val → f P = b P.val + ζ r)
    (P : I → U) (r : I → parameterDisk p K) (R : ℝ)
    (hr : ∀ i, π (P i) = (e (r i)).val ∧ ‖(r i).val‖ ≤ R ∧ ‖b (P i) + ζ (r i)‖ ≤ R)
    (n : ℕ) :
    ∀ i, π (n • P i) = (e (n • r i)).val ∧ ‖(n • r i).val‖ ≤ R ∧
      ‖b (n • P i) + ζ (n • r i)‖ ≤ R := by
  intro i
  obtain ⟨he,hx,hb⟩ := hr i
  have hm (x : K) : ‖(n:K)*x‖ ≤ ‖x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one K n)
  rw [vectorDiskMult H e π b ζ f hf (P i) (r i) he n,map_nsmul,map_nsmul,
    AddSubgroup.coe_nsmul,AddSubgroup.coe_nsmul,he]
  exact ⟨rfl,by rw [nsmul_eq_mul]; exact (hm _).trans hx,(hm _).trans hb⟩
theorem longDiskReach {I G : Type} [Finite I] [AddCommGroup G]
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (π : G →+ E.toAffine.Point) (b : G → K)
    (law : ∀ a d, π a ≠ 0 → π d ≠ 0 → π a + π d ≠ 0 →
      b (a+d) = b a + b d - (longAffineSlope E (π a) (π d) + E.a₁/2))
    (axis : ∀ a d, π a = 0 ∨ π d = 0 ∨ π a + π d = 0 → b (a+d) = b a + b d)
    (P : I → G)

    (R : ℝ) (hr : 0 < R) :
    ∃ W T : PowerSeries K, LongWEquation E W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∃ H : AddSubgroup E.toAffine.Point, ∃ e : parameterDisk p K ≃+ H,
      (∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val) ∧
      ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ∣ n → ∃ u : I → parameterDisk p K, ∀ i,
        π (n • P i) = (e (u i)).val ∧ ‖(u i).val‖ ≤ min R ((p:ℝ)^6)⁻¹ ∧
        ‖b (n • P i) + longL E W T (u i).val‖ ≤ min R ((p:ℝ)^6)⁻¹ := by
  obtain ⟨_,_,_,_,H₀,_,_,hH⟩ := longGroupEquiv p E h1 h2 h3 h4 h6
  obtain ⟨m,hm,mem⟩ := Q484.Height.longUniformMultiple p E H₀ hH
  obtain ⟨W,T,hw,ht,H,e,he,u,hu,shrink⟩ := longDiskShrink p E h1 h2 h3 h4 h6 π b law axis
    (fun i => m • P i) (fun i => (hH _).mp (by rw [map_nsmul]; exact mem _))
  obtain ⟨k,hk,_⟩ := (shrink R hr).exists
  obtain ⟨f,hf⟩ := longDiskHom p E W T h1 h2 h3 h4 h6 hw ht H e he π b
    (longDiskSlopeLaw E π b law axis)
  refine ⟨W,T,hw,ht,H,e,he,p^k*m,Nat.mul_pos (pow_pos hp.out.pos _) hm,?_⟩
  rintro n ⟨a,rfl⟩
  refine ⟨fun i => a • (p^k • u i),?_⟩
  rw [Nat.mul_comm (p^k*m)]
  simp only [mul_smul]
  exact vectorDiskMultiple H e π b (fun z => longL E W T z.val) f hf
    (fun i => p^k • m • P i) (fun i => p^k • u i) _ hk a
#print axioms longDiskReach
end Q484.HeightDisk
